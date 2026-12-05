import Mathlib

/-! Finite-sum lower bounds for the spectrum-amplified normalization in Benchmark III. -/

namespace QuantumCompetition.NormalizationFloor

open scoped BigOperators

/-- Every identity offset is bounded by the column's charged one-norm. -/
theorem column_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ) (o : ℝ) :
    o ^ 2 ≤ (|o + ∑ i ∈ s, w i| + ∑ i ∈ s, |w i|) ^ 2 := by
  have hs : |∑ i ∈ s, w i| ≤ ∑ i ∈ s, |w i| := Finset.abs_sum_le_sum_abs _ _
  have ht := abs_add_le (o + ∑ i ∈ s, w i) (-(∑ i ∈ s, w i))
  simp only [add_neg_cancel_right, abs_neg] at ht
  have bound : |o| ≤ |o + ∑ i ∈ s, w i| + ∑ i ∈ s, |w i| := by linarith
  have h := mul_self_le_mul_self (abs_nonneg o) bound
  simpa only [← sq, sq_abs] using h

/-- The radicand's second factor is a fixed system constant plus nonnegative
positive-spectrum and column slacks. This statement is independent of the ranks. -/
theorem factor_floor {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (eig : ι → ℝ) (mass offset : κ → ℝ) (c : ℝ)
    (h : ∀ k ∈ K, offset k ^ 2 ≤ mass k ^ 2) :
    -c ≤ 2 * ((∑ i ∈ I, |eig i|) + (∑ k ∈ K, mass k ^ 2) / 4) -
      (c + ((∑ i ∈ I, |eig i|) - ∑ i ∈ I, eig i) +
        (∑ k ∈ K, offset k ^ 2) / 2) := by
  have hs := Finset.sum_le_sum h
  have he := Finset.sum_le_sum (s := I) (fun i _ => neg_abs_le (eig i))
  rw [Finset.sum_neg_distrib] at he
  linarith

/-- Combine a strict positive gap floor and the second-factor floor. -/
theorem strict_radicand_floor {c g minimum l : ℝ} (hc : c < 0) (hg : minimum < g)
    (hm : 0 ≤ minimum) (hf : -c ≤ 2*l-g) : minimum * (-c) < g * (2*l-g) := by
  have h₁ := mul_lt_mul_of_pos_right hg (neg_pos.mpr hc)
  exact h₁.trans_le (mul_le_mul_of_nonneg_left hf (le_of_lt (lt_of_le_of_lt hm hg)))

#print axioms column_bound
#print axioms factor_floor
#print axioms strict_radicand_floor
end QuantumCompetition.NormalizationFloor
