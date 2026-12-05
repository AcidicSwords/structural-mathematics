import Mathlib

namespace QuantumCompetition.ParityReadout

/-- An additive observation distinguishing a difference-covering promise is injective everywhere. -/
theorem difference_cover {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (D : Set V) (A : V →+ W) (cover : ∀ z : V, ∃ x ∈ D, ∃ y ∈ D, z = x - y) :
    Set.InjOn A D ↔ Function.Injective A := by
  constructor
  · intro sep x y eq
    obtain ⟨u, hu, v, hv, e⟩ := cover (x - y)
    have h : A u - A v = 0 := by
      rw [← map_sub, ← e, map_sub, eq, sub_self]
    have uv := sep hu hv (sub_eq_zero.mp h)
    exact sub_eq_zero.mp (by simpa [uv] using e)
  · exact fun inj _ _ _ _ eq => inj eq

/-- Parseval and Cauchy give m² ≤ n. From nine points on this bounds
the mean absolute Walsh sum by (n+3)/4. -/
theorem large_fiber {n m : ℝ} (hn : 9 ≤ n) (second : m ^ 2 ≤ n) :
    4 * m ≤ n + 3 := by
  by_cases low : m ≤ 3
  · linarith
  · have first : 0 ≤ m - 1 := by linarith
    have third : 0 ≤ m - 3 := by linarith
    nlinarith [mul_nonneg first third]

/-- The pointwise square bound between consecutive odd absolute values. -/
theorem odd_amplitude (k : ℤ) (odd : Odd k) : 4 * |k| ≤ k ^ 2 + 3 := by
  rcases odd with ⟨t, ht⟩
  by_cases lo : k ≤ -3
  · rw [abs_of_nonpos (by omega : k ≤ 0)]
    nlinarith [mul_nonneg (by omega : 0 ≤ -k - 3) (by omega : 0 ≤ -k - 1)]
  by_cases hi : 3 ≤ k
  · rw [abs_of_nonneg (by omega : 0 ≤ k)]
    nlinarith [mul_nonneg (by omega : 0 ≤ k - 3) (by omega : 0 ≤ k - 1)]
  have mid : k = -1 ∨ k = 1 := by omega
  rcases mid with h | h <;> rw [h] <;> norm_num

/-- Adding the error paid by each occupied fiber gives the universal price
per lost label. Sizes and errors can be real-valued totals. -/
theorem aggregate {ι : Type*} (cells : Finset ι) (size errors : ι → ℝ)
    (price : ∀ c ∈ cells, 3 * (size c - 1) ≤ 8 * errors c) :
    3 * ((∑ c ∈ cells, size c) - cells.card) ≤ 8 * ∑ c ∈ cells, errors c := by
  have h := Finset.sum_le_sum price
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib] at h
  simpa using h

end QuantumCompetition.ParityReadout
