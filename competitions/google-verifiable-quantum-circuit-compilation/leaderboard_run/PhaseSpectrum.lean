import Mathlib

namespace QuantumCompetition.InversePhase

/-- If a phase feature is constant under a permutation that negates a test character,
its contribution to that character's signed sum vanishes. -/
theorem cancel_by_translation {ι : Type*} [Fintype ι]
    (τ : ι ≃ ι) (s f : ι → ℝ)
    (hs : ∀ i, s (τ i) = -s i) (hf : ∀ i, f (τ i) = f i) :
    ∑ i, s i * f i = 0 := by
  have hperm := τ.sum_comp (fun i => s i * f i)
  have hneg : ∑ i, s (τ i) * f (τ i) = -(∑ i, s i * f i) := by
    simp only [hs, hf, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- Pointwise phase errors modulo a period bound a signed sum modulo the same period. -/
theorem character_error_budget {ι : Type*} [Fintype ι]
    (p : ℝ) (s wind : ι → ℤ) (target model tol : ι → ℝ) (b : ℤ)
    (hs : ∀ i, |(s i : ℝ)| = 1)
    (hmodel : ∑ i, (s i : ℝ) * model i = p * (b : ℝ))
    (hpoint : ∀ i, |target i - model i - p * (wind i : ℝ)| ≤ tol i) :
    ∃ k : ℤ, |(∑ i, (s i : ℝ) * target i) - p * (k : ℝ)| ≤ ∑ i, tol i := by
  refine ⟨b + ∑ i, s i * wind i, ?_⟩
  have heq : (∑ i, (s i : ℝ) * target i) - p * ((b + ∑ i, s i * wind i : ℤ) : ℝ) =
      ∑ i, (s i : ℝ) * (target i - model i - p * (wind i : ℝ)) := by
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hmodel, mul_add, Finset.mul_sum]
    ring_nf
  rw [heq]
  calc
    _ ≤ ∑ i, |(s i : ℝ) * (target i - model i - p * (wind i : ℝ))| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, tol i := Finset.sum_le_sum (fun i _ => by simpa [abs_mul, hs] using hpoint i)

#print axioms cancel_by_translation
#print axioms character_error_budget

end QuantumCompetition.InversePhase
