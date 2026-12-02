import Mathlib

/-! A real-arithmetic resource bound for the competition's FeMoCo DFTHC/SOS normalization.
The mode index combines the organizer's rho and copy indices. The scalar base is
E_core - eta * beta_1 - E_upper. The separate binding program reads its host values. -/

namespace QuantumCompetition.DFTHC

open scoped BigOperators

variable {n b m : ℕ}

noncomputable def weightMass (w : Fin m → Fin b → ℝ) (offset : Fin m → ℝ) (i : Fin m) : ℝ :=
  |offset i + ∑ j, w i j| + ∑ j, |w i j|

noncomputable def normalization (e : Fin n → ℝ) (w : Fin m → Fin b → ℝ)
    (offset : Fin m → ℝ) : ℝ :=
  (∑ j, |e j|) + (∑ i, (weightMass w offset i) ^ 2) / 4

noncomputable def gap (base : ℝ) (e : Fin n → ℝ) (offset : Fin m → ℝ) : ℝ :=
  -base + (∑ j, |e j|) - (∑ j, e j) + (∑ i, (offset i) ^ 2) / 2

theorem offset_abs_le_mass (w : Fin m → Fin b → ℝ) (offset : Fin m → ℝ) (i : Fin m) :
    |offset i| ≤ weightMass w offset i := by
  unfold weightMass
  calc
    |offset i| = |(offset i + ∑ j, w i j) - ∑ j, w i j| := by rw [add_sub_cancel_right]
    _ ≤ |offset i + ∑ j, w i j| + |∑ j, w i j| := abs_sub _ _
    _ ≤ _ := add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _

theorem twice_normalization_sub_gap (base : ℝ) (e : Fin n → ℝ)
    (w : Fin m → Fin b → ℝ) (offset : Fin m → ℝ) :
    base ≤ 2 * normalization e w offset - gap base e offset := by
  have hs : (∑ i, (offset i) ^ 2) ≤ ∑ i, (weightMass w offset i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    calc
      (offset i) ^ 2 = |offset i| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (offset_abs_le_mass w offset i) 2
  have he : 0 ≤ (∑ j, |e j|) + ∑ j, e j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonneg (fun j _ => by linarith [neg_le_abs (e j)])
  unfold normalization gap
  linarith

theorem effective_normalization_floor (base floor : ℝ) (e : Fin n → ℝ)
    (w : Fin m → Fin b → ℝ) (offset : Fin m → ℝ)
    (hbase : 0 < base) (hfloor : 0 ≤ floor) (accepted : floor < gap base e offset) :
    Real.sqrt (floor * base) <
      Real.sqrt (gap base e offset * (2 * normalization e w offset - gap base e offset)) := by
  apply Real.sqrt_lt_sqrt (mul_nonneg hfloor hbase.le)
  calc
    floor * base < gap base e offset * base := mul_lt_mul_of_pos_right accepted hbase
    _ ≤ _ := mul_le_mul_of_nonneg_left (twice_normalization_sub_gap base e w offset)
      (le_trans hfloor accepted.le)

end QuantumCompetition.DFTHC
