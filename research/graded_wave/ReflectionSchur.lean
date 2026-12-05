import Mathlib
import SpectralCertificates.ContextualDegree

/-!
# Reflection--Schur bridge, the algebraic core

A large fixed-point equation is equivalent to a small one when its base
operator is invertible. The equivalence is over arbitrary types and maps;
linearity, positivity, and the determinant formula are separate hypotheses
of the graph application. This captures an exact no-crossing reconstruction.
-/

namespace SpectralCertificates.ReflectionSchur

universe u v

variable {V : Type u} {W : Type v}

/-- The original equation on the larger carrier. -/
def LargeFixed (L : V → V) (B : W → V) (C : V → W) : Type u :=
  {x : V // L x = B (C x)}

/-- Its interface response on the smaller carrier. -/
def SmallFixed (G : V → V) (B : W → V) (C : V → W) : Type v :=
  {z : W // z = C (G (B z))}

/-- Every original solution determines the unique compatible interface solution. -/
theorem large_to_small (L G : V → V) (B : W → V) (C : V → W)
    (hGL : ∀ x, G (L x) = x) (x : V) (hx : L x = B (C x)) :
    C x = C (G (B (C x))) := by
  have h : x = G (B (C x)) := by
    calc
      x = G (L x) := (hGL x).symm
      _ = G (B (C x)) := congrArg G hx
  exact congrArg C h

/-- Every interface solution reconstructs a full solution. -/
theorem small_to_large (L G : V → V) (B : W → V) (C : V → W)
    (hLG : ∀ x, L (G x) = x) (z : W) (hz : z = C (G (B z))) :
    L (G (B z)) = B (C (G (B z))) := by
  calc
    L (G (B z)) = B z := hLG (B z)
    _ = B (C (G (B z))) := congrArg B hz

/-- The exact two-way reconstruction. -/
def fixedEquiv (L G : V → V) (B : W → V) (C : V → W)
    (hLG : ∀ x, L (G x) = x) (hGL : ∀ x, G (L x) = x) :
    LargeFixed L B C ≃ SmallFixed G B C where
  toFun x :=
    ⟨C x.val, large_to_small L G B C hGL x.val x.property⟩
  invFun z :=
    ⟨G (B z.val), small_to_large L G B C hLG z.val z.property⟩
  left_inv x := by
    apply Subtype.ext
    change G (B (C x.val)) = x.val
    calc
      G (B (C x.val)) = G (L x.val) := congrArg G x.property.symm
      _ = x.val := hGL x.val
  right_inv z := by
    apply Subtype.ext
    exact z.property.symm

/-- Neither side hides additional solutions nor invents inaccessible ones. -/
theorem fixed_exists_iff (L G : V → V) (B : W → V) (C : V → W)
    (hLG : ∀ x, L (G x) = x) (hGL : ∀ x, G (L x) = x) :
    (∃ x : V, L x = B (C x)) ↔ (∃ z : W, z = C (G (B z))) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨C x, large_to_small L G B C hGL x hx⟩
  · rintro ⟨z, hz⟩
    exact ⟨G (B z), small_to_large L G B C hLG z hz⟩


/-! Boolean Möbius inversion translates complete deletion/absence profiles
into inclusion coefficients; the graph-specific principal-minor identities
are source premises, not supplied by this theorem. -/
section BooleanTranslation

variable {R : Type*} [CommRing R]

open ContextualDegree

theorem deletion_to_inclusion (D U : Finset ℕ → R)
    (h : ∀ S, D S = zeta (fun T => (-1 : R) ^ T.card * U T) S)
    (S : Finset ℕ) :
    mobius D S = (-1 : R) ^ S.card * U S := by
  have eq_fun : D = zeta (fun T => (-1 : R) ^ T.card * U T) := funext h
  rw [eq_fun]
  exact mobius_zeta (G := R) (fun T : Finset ℕ => (-1 : R) ^ T.card * U T) S

end BooleanTranslation


/-! Terminal distance polarization over *any commutative ring*.
The identity reconstructs twice the cross interaction, not the cross
interaction itself. In even characteristic, inverse-of-two is not available. -/
section TerminalPolarization

variable {K : Type*} [CommRing K] {ι : Type*}

/-- The squared-distance expression associated to a pairing chart. -/
def resistanceOfPairing (G : ι → ι → K) (u v : ι) : K :=
  G u u + G v v - 2 * G u v

/-- Four pairwise distance measurements determine twice the cross coupling.
    This statement never silently divides by two in characteristic two. -/
theorem terminal_polarization (G : ι → ι → K) (a b c d : ι) :
    (2 : K) * (G a c - G a d - G b c + G b d) =
       resistanceOfPairing G a d + resistanceOfPairing G b c -
       resistanceOfPairing G a c - resistanceOfPairing G b d := by
  unfold resistanceOfPairing
  ring

end TerminalPolarization

end SpectralCertificates.ReflectionSchur
