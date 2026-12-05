import Mathlib

/-!
# JP.01 and JP.04: elementary positive kernel and summation budget.

The following formal statements cover only the finite weighted
square identity and the numerical summation step. The measure-theoretic
Gramian, Smith factorization, moving-cut determinant and sampling bounds,
and the external complexity results are separate mathematical obligations.
-/
namespace SpectralCertificates.JetPorts

theorem positive_weighted_square_zero_iff {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (∑ i, w i * (x i)^2) = 0 ↔ ∀ i, x i = 0 := by
  classical
  constructor
  · intro h i
    have hle : w i * (x i)^2 ≤ ∑ j, w j * (x j)^2 := by
      apply Finset.single_le_sum
      · intro j _
        exact mul_nonneg (hw j).le (sq_nonneg (x j))
      · exact Finset.mem_univ i
    rw [h] at hle
    by_contra hn
    have hp : 0 < w i * (x i)^2 :=
      mul_pos (hw i) (sq_pos_of_ne_zero hn)
    exact (not_lt_of_ge hle) hp
  · intro h
    simp [h]

/-- Once fixed-minor multiplicities and averaged per-node bounds have
    been obtained, the global budget follows by summing. -/
theorem summed_budget {ι : Type*} [Fintype ι]
    (a j : ι → ℝ) (c B : ℝ)
    (hc : 0 < c) (hlocal : ∀ i, c * j i ≤ a i)
    (hglobal : (∑ i, a i) ≤ B) :
    (∑ i, j i) ≤ B / c := by
  apply (le_div_iff₀ hc).2
  calc
    (∑ i, j i) * c = ∑ i, c * j i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ ≤ ∑ i, a i := Finset.sum_le_sum (fun i _ => hlocal i)
    _ ≤ B := hglobal

#print axioms positive_weighted_square_zero_iff
#print axioms summed_budget

end SpectralCertificates.JetPorts
