import Mathlib

/-!
# A source-bound wave coset observer

This module supplies the operator/observer kernel of the goal-relative wave
continuation.  The input is an additive character, supplied with its two
multiplicativity laws, rather than an unevidenced assumption about a Walsh
inverse.  These statements hold over **commutative rings**, including `ZMod`.

An independent written construction specializes the character to binary signs
and proves the sharp Smith/Boolean moment count.  This file proves the
composition and all-future observation result, not that arithmetic cardinality.
-/

namespace SpectralCertificates.WaveCoset

variable {G Q H R : Type*}
variable [AddCommGroup G] [Fintype G]
variable [AddCommGroup Q] [AddCommGroup H]
variable [CommRing R]

/-- A scalar observation of an entire physical amplitude state. -/
def observe (χ : Q → G → R) (v : G → R) (q : Q) : R :=
  ∑ x : G, χ q x * v x

/-- Translation acts on physical amplitudes by shifting the source index. -/
def shift (h : G) (v : G → R) : G → R := fun x => v (x + h)

/-- Phase multiplication acts diagonally in physical coordinates. -/
def phase (χ : Q → G → R) (p : Q) (v : G → R) : G → R :=
  fun x => χ p x * v x

/-- A character preserves addition of mode indices as multiplication. -/
def ModeLaw (χ : Q → G → R) : Prop :=
  ∀ q p x, χ (q + p) x = χ q x * χ p x

/-- A character preserves addition of physical indices as multiplication. -/
def ShiftLaw (χ : Q → G → R) : Prop :=
  ∀ q x h, χ q (x + h) = χ q x * χ q h

theorem observe_phase (χ : Q → G → R) (hχ : ModeLaw χ)
    (v : G → R) (q p : Q) :
    observe χ (phase χ p v) q = observe χ v (q + p) := by
  classical
  unfold observe phase
  apply Finset.sum_congr rfl
  intro x hx
  rw [hχ q p x]
  ring

theorem observe_shift (χ : Q → G → R) (hχ : ShiftLaw χ)
    (v : G → R) (q : Q) (h : G) :
    observe χ (shift h v) q = χ q (-h) * observe χ v q := by
  classical
  let e : G ≃ G := {
    toFun := fun x => x + h
    invFun := fun x => x - h
    left_inv := by intro x; simp
    right_inv := by intro x; simp
  }
  have perm := e.sum_comp (fun y : G => χ q (y - h) * v y)
  calc
    observe χ (shift h v) q
        = ∑ x : G, χ q (x - h) * v x := by
            simpa only [observe, shift, e, add_sub_cancel_right] using perm
    _ = χ q (-h) * observe χ v q := by
          unfold observe
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [sub_eq_add_neg, hχ q x (-h)]
          ring

/-- The observations which can be reached from one chosen receiver by
permitted phase directions `φ : H →+ Q`. -/
def coset (χ : Q → G → R) (φ : H →+ Q) (q₀ : Q) (v : G → R) : H → R :=
  fun t => observe χ v (q₀ + φ t)

/-- The kernel relation of the receiver's complete coset profile. -/
def SameCoset (χ : Q → G → R) (φ : H →+ Q) (q₀ : Q)
    (v w : G → R) : Prop := coset χ φ q₀ v = coset χ φ q₀ w

theorem coset_phase (χ : Q → G → R) (hχ : ModeLaw χ)
    (φ : H →+ Q) (q₀ : Q) (v : G → R) (p t : H) :
    coset χ φ q₀ (phase χ (φ p) v) t = coset χ φ q₀ v (t + p) := by
  unfold coset
  rw [observe_phase χ hχ v (q₀ + φ t) (φ p)]
  simp only [map_add]
  rw [add_assoc]

theorem coset_shift (χ : Q → G → R) (hχ : ShiftLaw χ)
    (φ : H →+ Q) (q₀ : Q) (v : G → R) (h : G) (t : H) :
    coset χ φ q₀ (shift h v) t =
      χ (q₀ + φ t) (-h) * coset χ φ q₀ v t := by
  exact observe_shift χ hχ v (q₀ + φ t) h

theorem sameCoset_phase (χ : Q → G → R) (hχ : ModeLaw χ)
    (φ : H →+ Q) (q₀ : Q) (v w : G → R) (p : H)
    (h : SameCoset χ φ q₀ v w) :
    SameCoset χ φ q₀ (phase χ (φ p) v) (phase χ (φ p) w) := by
  unfold SameCoset at *
  funext t
  rw [coset_phase χ hχ φ q₀ v p t, coset_phase χ hχ φ q₀ w p t, h]

theorem sameCoset_shift (χ : Q → G → R) (hχ : ShiftLaw χ)
    (φ : H →+ Q) (q₀ : Q) (v w : G → R) (h₀ : G)
    (h : SameCoset χ φ q₀ v w) :
    SameCoset χ φ q₀ (shift h₀ v) (shift h₀ w) := by
  unfold SameCoset at *
  funext t
  rw [coset_shift χ hχ φ q₀ v h₀ t, coset_shift χ hχ φ q₀ w h₀ t, h]

/-- The primitive lawful grammar consists of phases in the admitted subgroup
and arbitrary address shifts.  No arbitrary physical matrix is admitted. -/
def action (χ : Q → G → R) (φ : H →+ Q) : H ⊕ G → (G → R) → (G → R)
  | .inl p => phase χ (φ p)
  | .inr h => shift h

/-- First action in the word is executed first. -/
def run (χ : Q → G → R) (φ : H →+ Q) (v : G → R) : List (H ⊕ G) → (G → R)
  | [] => v
  | a :: rest => run χ φ (action χ φ a v) rest

theorem sameCoset_action (χ : Q → G → R) (hq : ModeLaw χ) (hx : ShiftLaw χ)
    (φ : H →+ Q) (q₀ : Q) (v w : G → R) (a : H ⊕ G)
    (h : SameCoset χ φ q₀ v w) :
    SameCoset χ φ q₀ (action χ φ a v) (action χ φ a w) := by
  cases a with
  | inl p => exact sameCoset_phase χ hq φ q₀ v w p h
  | inr x => exact sameCoset_shift χ hx φ q₀ v w x h

theorem sameCoset_run (χ : Q → G → R) (hq : ModeLaw χ) (hx : ShiftLaw χ)
    (φ : H →+ Q) (q₀ : Q) (v w : G → R) (xs : List (H ⊕ G))
    (h : SameCoset χ φ q₀ v w) :
    SameCoset χ φ q₀ (run χ φ v xs) (run χ φ w xs) := by
  induction xs generalizing v w with
  | nil => exact h
  | cons a xs ih =>
      exact ih _ _ (sameCoset_action χ hq hx φ q₀ v w a h)

/-- No smaller behavioral equivalence can identify distinct coset profiles,
because each is exposed by one permitted phase.  Conversely, the profile is
stable under *every* permitted future word. -/
theorem allFuture_eq_iff_coset (χ : Q → G → R) (hq : ModeLaw χ) (hx : ShiftLaw χ)
    (φ : H →+ Q) (q₀ : Q) (v w : G → R) :
    (∀ xs : List (H ⊕ G),
       observe χ (run χ φ v xs) q₀ = observe χ (run χ φ w xs) q₀) ↔
      SameCoset χ φ q₀ v w := by
  constructor
  · intro future
    unfold SameCoset
    funext t
    have one := future [Sum.inl t]
    change observe χ (phase χ (φ t) v) q₀ =
      observe χ (phase χ (φ t) w) q₀ at one
    exact (observe_phase χ hq v q₀ (φ t)).symm.trans
      (one.trans (observe_phase χ hq w q₀ (φ t)))
  · intro h xs
    have after := sameCoset_run χ hq hx φ q₀ v w xs h
    unfold SameCoset at after
    have current := congrFun after (0 : H)
    simpa only [coset, map_zero, add_zero] using current

end SpectralCertificates.WaveCoset