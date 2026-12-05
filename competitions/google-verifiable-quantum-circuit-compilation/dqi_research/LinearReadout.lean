import Mathlib

namespace QuantumCompetition.LinearReadout

/-- A fixed decoder for g cells with w coefficient bits per cell must have
enough descriptions to range over all m independent d-bit observations.
The choice of parameters from the desired observations can be arbitrary. -/
theorem universal_capacity {m d g w : ℕ}
    (decode : (Fin g → Fin w → Bool) → Fin m → Fin d → Bool)
    (universal : Function.Surjective decode) : d * m ≤ w * g := by
  have hc := Fintype.card_le_of_surjective decode universal
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

/-- In the competition, each vector-linear response uses 840 coefficients
per cell. This lower bound applies even to amplitude-dependent cell labels. -/
theorem benchmark_minimum {g : ℕ}
    (decode : (Fin g → Fin 840 → Bool) → Fin 4095 → Fin 12 → Bool)
    (universal : Function.Surjective decode) : 59 ≤ g := by
  have h := universal_capacity decode universal
  omega

/-- Quotient and remainder implement 59 site-only cells of capacity 70. -/
def chunk (j : Fin 4095) : Fin 59 × Fin 70 :=
  (⟨j.val / 70, by omega⟩, ⟨j.val % 70, by omega⟩)

theorem chunk_injective : Function.Injective chunk := by
  intro i j e
  have hi := congrArg (fun p : Fin 59 × Fin 70 => p.1.val) e
  have hj := congrArg (fun p : Fin 59 × Fin 70 => p.2.val) e
  simp [chunk] at hi hj
  apply Fin.ext
  omega

/-- Over any field the first r positive powers interpolate arbitrary values
on r different nonzero sites, including arbitrary trace-dual mask weights. -/
theorem interpolate_cell {F : Type*} [Field F] {r : ℕ}
    (x : Fin r → F) (distinct : Function.Injective x) (nonzero : ∀ j, x j ≠ 0)
    (mask : Fin r → F) :
    ∃ c : Fin r → F, ∀ j, ∑ i, c i * x j ^ ((i : ℕ) + 1) = mask j := by
  classical
  have unit : IsUnit (Matrix.vandermonde x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr distinct))
  obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit (fun j => mask j / x j)
  refine ⟨c, fun j => ?_⟩
  have atj := congrFun hc j
  change (∑ i : Fin r, x j ^ (i : ℕ) * c i) = mask j / x j at atj
  calc
    _ = (∑ i : Fin r, x j ^ (i : ℕ) * c i) * x j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = mask j := by rw [atj, div_mul_cancel₀ _ (nonzero j)]

/-- A cyclic cell with t elements has an explicit Fourier readout. In
characteristic two, an odd t has (t : F) = 1. -/
theorem fiber_response {F : Type*} [Field F] [DecidableEq F]
    (t : ℕ) (a ratio : F) (cycle : ratio ^ t = 1) (unitSize : (t : F) = 1) :
    (∑ k ∈ Finset.range t, a * ratio ^ (k + 1)) = if ratio = 1 then a else 0 := by
  by_cases same : ratio = 1
  · simp [same, nsmul_eq_mul, unitSize]
  · have prod := geom_sum_mul ratio t
    rw [cycle, sub_self] at prod
    have hz := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr same)
    simp only [if_neg same, pow_succ, ← Finset.mul_sum, ← Finset.sum_mul, hz, zero_mul, mul_zero]

end QuantumCompetition.LinearReadout
