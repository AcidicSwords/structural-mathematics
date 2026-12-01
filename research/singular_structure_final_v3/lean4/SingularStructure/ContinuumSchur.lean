import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.NoncommRing

/-!
# Continuum Operator Woodbury-Schur Splitting & Monotone Resolvent Sandwich

Stated over an arbitrary associative ring `R` (covering infinite-dimensional
bounded linear operators `B(X)` on Banach lattices as well as finite matrices):

1. `woodbury_schur_right_inv` & `woodbury_schur_left_inv`:
   `(1 - (S + U V))⁻¹ = R_S + R_S U (1 - V R_S U)⁻¹ V R_S`.
2. `resolvent_pos_monotone`: `S₁ ≤ S₂` and nonnegative resolvents imply `R₁ ≤ R₂`.
-/

namespace SingularStructure

section OperatorWoodbury

variable {R : Type*} [Ring R]

theorem woodbury_schur_right_inv {S U V R_S M_inv : R}
    (hRS : (1 - S) * R_S = 1)
    (hM : (1 - V * R_S * U) * M_inv = 1) :
    (1 - (S + U * V)) * (R_S + R_S * U * M_inv * V * R_S) = 1 := by
  have h1 : (1 - S) * (R_S + R_S * U * M_inv * V * R_S) =
      1 + U * M_inv * V * R_S := by
    calc
      (1 - S) * (R_S + R_S * U * M_inv * V * R_S)
        = (1 - S) * R_S + ((1 - S) * R_S) * U * M_inv * V * R_S := by noncomm_ring
      _ = 1 + 1 * U * M_inv * V * R_S := by rw [hRS]
      _ = 1 + U * M_inv * V * R_S := by simp
  have h2 : U * V * (R_S + R_S * U * M_inv * V * R_S) =
      U * M_inv * V * R_S := by
    have hM' : V * R_S * U * M_inv = M_inv - 1 := by
      have : M_inv - V * R_S * U * M_inv = 1 := by simpa [sub_mul, one_mul] using hM
      calc
        V * R_S * U * M_inv = M_inv - (M_inv - V * R_S * U * M_inv) := by noncomm_ring
        _ = M_inv - 1 := by rw [this]
    calc
      U * V * (R_S + R_S * U * M_inv * V * R_S)
        = U * V * R_S + U * (V * R_S * U * M_inv) * V * R_S := by noncomm_ring
      _ = U * V * R_S + U * (M_inv - 1) * V * R_S := by rw [hM']
      _ = U * M_inv * V * R_S := by noncomm_ring
  calc
    (1 - (S + U * V)) * (R_S + R_S * U * M_inv * V * R_S)
      = (1 - S) * (R_S + R_S * U * M_inv * V * R_S) -
        U * V * (R_S + R_S * U * M_inv * V * R_S) := by noncomm_ring
    _ = (1 + U * M_inv * V * R_S) - U * M_inv * V * R_S := by rw [h1, h2]
    _ = 1 := by noncomm_ring

theorem woodbury_schur_left_inv {S U V R_S M_inv : R}
    (hRS : R_S * (1 - S) = 1)
    (hM : M_inv * (1 - V * R_S * U) = 1) :
    (R_S + R_S * U * M_inv * V * R_S) * (1 - (S + U * V)) = 1 := by
  have h1 : (R_S + R_S * U * M_inv * V * R_S) * (1 - S) =
      1 + R_S * U * M_inv * V := by
    calc
      (R_S + R_S * U * M_inv * V * R_S) * (1 - S)
        = R_S * (1 - S) + R_S * U * M_inv * V * (R_S * (1 - S)) := by noncomm_ring
      _ = 1 + R_S * U * M_inv * V * 1 := by rw [hRS]
      _ = 1 + R_S * U * M_inv * V := by simp
  have h2 : (R_S + R_S * U * M_inv * V * R_S) * (U * V) =
      R_S * U * M_inv * V := by
    have hM' : M_inv * V * R_S * U = M_inv - 1 := by
      have : M_inv - M_inv * V * R_S * U = 1 := by
        simpa [mul_sub, mul_one, mul_assoc] using hM
      calc
        M_inv * V * R_S * U = M_inv - (M_inv - M_inv * V * R_S * U) := by noncomm_ring
        _ = M_inv - 1 := by rw [this]
    calc
      (R_S + R_S * U * M_inv * V * R_S) * (U * V)
        = R_S * U * V + R_S * U * (M_inv * V * R_S * U) * V := by noncomm_ring
      _ = R_S * U * V + R_S * U * (M_inv - 1) * V := by rw [hM']
      _ = R_S * U * M_inv * V := by noncomm_ring
  calc
    (R_S + R_S * U * M_inv * V * R_S) * (1 - (S + U * V))
      = (R_S + R_S * U * M_inv * V * R_S) * (1 - S) -
        (R_S + R_S * U * M_inv * V * R_S) * (U * V) := by noncomm_ring
    _ = (1 + R_S * U * M_inv * V) - R_S * U * M_inv * V := by rw [h1, h2]
    _ = 1 := by noncomm_ring

end OperatorWoodbury

section MonotoneResolvent

variable {R : Type*} [OrderedRing R]

theorem resolvent_pos_monotone {S₁ S₂ R₁ R₂ : R}
    (h₁ : R₁ * (1 - S₁) = 1) (h₂ : (1 - S₂) * R₂ = 1)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hS : S₁ ≤ S₂) :
    R₁ ≤ R₂ := by
  have hid : R₂ - R₁ = R₁ * (S₂ - S₁) * R₂ := by
    calc
      R₁ * (S₂ - S₁) * R₂
        = R₁ * ((1 - S₁) - (1 - S₂)) * R₂ := by noncomm_ring
      _ = (R₁ * (1 - S₁)) * R₂ - R₁ * ((1 - S₂) * R₂) := by noncomm_ring
      _ = 1 * R₂ - R₁ * 1 := by rw [h₁, h₂]
      _ = R₂ - R₁ := by simp
  have hdiff : 0 ≤ R₂ - R₁ := by
    rw [hid]
    exact mul_nonneg (mul_nonneg hR₁ (sub_nonneg.mpr hS)) hR₂
  exact sub_nonneg.mp hdiff

end MonotoneResolvent

end SingularStructure
