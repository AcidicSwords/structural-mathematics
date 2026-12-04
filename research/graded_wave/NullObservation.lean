import Mathlib

/-!
# Zero-only observation, dual pullback, and a finite modular discriminator

This experimental module connects the existing contextual observer calculus
with an exact negative observation: only whether an R-linear test vanishes.
It does not assert the Z/m unit-orbit converse or orbit-counting theorem;
those are written and independently tested in GOAL_RELATIVE_WAVES.md §11.
-/

namespace SpectralCertificates.NullObservation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The statement that one lawful linear probe is dark on a state. -/
def Dark (x : M) (f : M →ₗ[R] R) : Prop := f x = 0

/-- The space of all tests that must be dark on a given state. -/
def darkSpace (x : M) : Submodule R (M →ₗ[R] R) where
  carrier := { f | f x = 0 }
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change f x = 0 at hf
    change g x = 0 at hg
    change (f + g) x = 0
    simp [hf, hg]
  smul_mem' := by
    intro a f hf
    change f x = 0 at hf
    change (a • f) x = 0
    simp [hf]

/-- Pulling a question backward through an operator is equivalent to computing
its future answer; no inverse operator is required. -/
theorem dark_pullback (T : M →ₗ[R] M) (x : M) (f : M →ₗ[R] R) :
    Dark (T x) f ↔ Dark x (f.comp T) := Iff.rfl

/-- Exact operator action on the absence-space representation. -/
theorem darkSpace_pullback (T : M →ₗ[R] M) (x : M) (f : M →ₗ[R] R) :
    f ∈ darkSpace (T x) ↔ (f.comp T) ∈ darkSpace x := Iff.rfl

/-- Two states with the same complete negative signature remain
indistinguishable after an arbitrary common linear transformation. -/
theorem dark_equiv_map (T : M →ₗ[R] M) (x y : M)
    (h : ∀ f : M →ₗ[R] R, Dark x f ↔ Dark y f) :
    ∀ f : M →ₗ[R] R, Dark (T x) f ↔ Dark (T y) f := by
  intro f
  exact h (f.comp T)

/-- Multiplication by a unit cannot change whether a reading is exactly zero,
even when the coefficient ring has zero divisors. -/
theorem dark_unit (u : Rˣ) (x : M) (f : M →ₗ[R] R) :
    Dark ((u : R) • x) f ↔ Dark x f := by
  change f ((u : R) • x) = 0 ↔ f x = 0
  rw [map_smul]
  constructor
  · intro h
    have hz : (u : R) * f x = 0 := by
      simpa only [smul_eq_mul] using h
    calc
      f x = (↑(u⁻¹) : R) * ((u : R) * f x) := by simp [mul_assoc]
      _ = 0 := by simp [hz]
  · intro h
    simp [h]

theorem darkSpace_unit (u : Rˣ) (x : M) :
    darkSpace (R := R) ((u : R) • x) = darkSpace (R := R) x := by
  apply Submodule.ext
  intro f
  change f ((u : R) • x) = 0 ↔ f x = 0
  exact dark_unit (R := R) (M := M) u x f

/-- A Galois connection between collections of states and collections of
relations that vanish on every state. Negation is encoded as a *relation*:
the zero-test relation, not as a purported inverse state. -/
def nullTests (A : Set M) : Set (M →ₗ[R] R) :=
  { f | ∀ x ∈ A, f x = 0 }

def nullStates (B : Set (M →ₗ[R] R)) : Set M :=
  { x | ∀ f ∈ B, f x = 0 }

theorem null_galois (A : Set M) (B : Set (M →ₗ[R] R)) :
    A ⊆ nullStates B ↔ B ⊆ nullTests A := by
  constructor
  · intro h f hf x hx
    exact h hx f hf
  · intro h x hx f hf
    exact h hf x hx

/-- Explicit interference discriminator over a ring with zero divisors.
Both isolated readings are nonzero, but their combination is dark for only
one state. A minus sign is a legal coefficient in ZMod 16. -/
theorem dark_interference_witness :
    (2 : ZMod 16) ≠ 0 ∧ (6 : ZMod 16) ≠ 0 ∧
    (13 : ZMod 16) * 2 + 6 = 0 ∧
    (13 : ZMod 16) * 2 + 2 ≠ 0 := by
  decide

/-- Three is invertible modulo 16. Scaling preserves every zero response,
although the original coefficient vectors are unequal. -/
theorem dark_unit_witness :
    (3 : ZMod 16) * 2 = 6 ∧
    (3 : ZMod 16) * 6 = 2 ∧
    (2 : ZMod 16) ≠ 6 := by
  decide

end SpectralCertificates.NullObservation
