import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# Involution-Induced Cancellation & The Repeated-Squaring Identity

1. `involution_skew_diag_zero`: `P^2 = 1` and `P S P = -S` imply
   `(1 + P) S (1 + P) = 0` and `(1 - P) S (1 - P) = 0` over any associative ring.
2. `involution_defect_isolation`: Isolates the pure symmetry-breaking defect `Δ`
   under `M = S + Δ`.
3. `repeated_squaring_identity`: `(1 - t) ∏_{j < m} (1 + t^(2^j)) = 1 - t^(2^m)`.
-/

open scoped BigOperators

namespace SingularStructure

section Involution

variable {R : Type*} [Ring R]

theorem involution_skew_diag_zero {P S : R} (hP : P * P = 1) (hS : P * S * P = -S) :
    (1 + P) * S * (1 + P) = 0 ∧ (1 - P) * S * (1 - P) = 0 := by
  have hPS : P * S = -S * P := by
    calc
      P * S = P * S * 1 := by rw [mul_one]
      _ = P * S * (P * P) := by rw [hP]
      _ = (P * S * P) * P := by rw [mul_assoc]
      _ = (-S) * P := by rw [hS]
  constructor
  · calc
      (1 + P) * S * (1 + P)
        = S + P * S + S * P + P * S * P := by noncomm_ring
      _ = S + (-S * P) + S * P + (-S) := by rw [hPS, hS]
      _ = 0 := by noncomm_ring
  · calc
      (1 - P) * S * (1 - P)
        = S - P * S - S * P + P * S * P := by noncomm_ring
      _ = S - (-S * P) - S * P + (-S) := by rw [hPS, hS]
      _ = 0 := by noncomm_ring

theorem involution_defect_isolation {P S Δ : R} (hP : P * P = 1) (hS : P * S * P = -S) :
    (1 + P) * (S + Δ) * (1 + P) = (1 + P) * Δ * (1 + P) ∧
    (1 - P) * (S + Δ) * (1 - P) = (1 - P) * Δ * (1 - P) := by
  obtain ⟨hplus, hminus⟩ := involution_skew_diag_zero hP hS
  constructor
  · calc
      (1 + P) * (S + Δ) * (1 + P)
        = (1 + P) * S * (1 + P) + (1 + P) * Δ * (1 + P) := by noncomm_ring
      _ = (1 + P) * Δ * (1 + P) := by rw [hplus, zero_add]
  · calc
      (1 - P) * (S + Δ) * (1 - P)
        = (1 - P) * S * (1 - P) + (1 - P) * Δ * (1 - P) := by noncomm_ring
      _ = (1 - P) * Δ * (1 - P) := by rw [hminus, zero_add]

end Involution

theorem repeated_squaring_identity {R : Type*} [CommRing R] (t : R) :
    ∀ m : ℕ, (1 - t) * ∏ j ∈ Finset.range m, (1 + t ^ (2 ^ j)) = 1 - t ^ (2 ^ m) := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hsq : (t ^ (2 ^ k)) ^ 2 = t ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, pow_succ]
    calc
      (1 - t ^ (2 ^ k)) * (1 + t ^ (2 ^ k))
        = 1 - (t ^ (2 ^ k)) ^ 2 := by ring
      _ = 1 - t ^ (2 ^ (k + 1)) := by rw [hsq]

end SingularStructure
