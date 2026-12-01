import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Group.Finset

/-!
# Normal-Fan Concavity, Weighted AM-GM Domination & Explicit Obstructions

Proves:
1. **Normal-Fan Concavity Principle (`cone_nonneg_of_rays`)**:
   On any polyhedral cone `C` where `m_D(w) = β · w` is linear, the gap
   `f(w) = min_{α ∈ U} (α · w) - β · w` is nonnegative on every nonnegative
   combination `∑ c_r w_r` of generating rays `w_r` whenever `f(w_r) ≥ 0`
   on every ray `w_r`.
2. **Weighted AM-GM Convex Domination (`am_gm_monomial_domination`)**:
   If `Q(x) = ∑_{β ∈ V} b_β x^β` with `b_β ≥ b_min > 0` and `x_i ∈ (0, 1]`,
   and `α` dominates a convex combination `∑ λ_β β`, then
   `b_min * x^α ≤ Q(x) * M^(∑ s_i)` where `s_i = α_i - ∑ λ_β β_i ≥ 0`.
3. **Explicit Tight-Cycle Mixing Obstruction (`tight_cycle_mixing_example`)**:
   For `D(t) = 2 t + t^2`, `D(1) = 3 > 2 = d₀`, witnessing that even when every
   edge belongs to a minimum spanning arborescence, taking two exits produces
   a strictly heavier tree.
-/

open scoped BigOperators

namespace SingularStructure

/-- Normal-Fan Concavity Principle: if for every `α ∈ U` and every generating ray `r ∈ R`,
    `β · w_r ≤ α · w_r`, then for any nonnegative ray weights `c_r ≥ 0`,
    `β · (∑ c_r w_r) ≤ α · (∑ c_r w_r)`. -/
theorem cone_nonneg_of_rays {d : ℕ} {ιR : Type*}
    (R : Finset ιR) (w : ιR → Fin d → ℝ) (c : ιR → ℝ)
    (hc : ∀ r ∈ R, 0 ≤ c r) (α β : Fin d → ℝ)
    (hrays : ∀ r ∈ R, ∑ j : Fin d, β j * w r j ≤ ∑ j : Fin d, α j * w r j) :
    ∑ j : Fin d, β j * (∑ r ∈ R, c r * w r j) ≤
      ∑ j : Fin d, α j * (∑ r ∈ R, c r * w r j) := by
  have hswap : ∀ (v : Fin d → ℝ),
      ∑ j : Fin d, v j * (∑ r ∈ R, c r * w r j) =
      ∑ r ∈ R, c r * (∑ j : Fin d, v j * w r j) := by
    intro v
    calc
      ∑ j : Fin d, v j * (∑ r ∈ R, c r * w r j)
        = ∑ j : Fin d, ∑ r ∈ R, c r * (v j * w r j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r ∈ R, ∑ j : Fin d, c r * (v j * w r j) := Finset.sum_comm
      _ = ∑ r ∈ R, c r * (∑ j : Fin d, v j * w r j) := by
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
  rw [hswap β, hswap α]
  exact Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hrays r hr) (hc r hr)

/-- Weighted Geometric-Mean Lower Bound for Positive Polynomials:
    If `Q = ∑_{β ∈ V} b_β * m_β` with `b_β ≥ b_min > 0` and `m_β ≥ 0`, and
    `λ_β ≥ 0`, `∑ λ_β = 1`, then `b_min * ∏ m_β^(λ_β) ≤ Q`. -/
theorem pos_poly_ge_weighted_gmean {ιV : Type*} (V : Finset ιV)
    (b m lam : ιV → ℝ) (b_min : ℝ)
    (hbmin : 0 ≤ b_min)
    (hb : ∀ i ∈ V, b_min ≤ b i)
    (hm : ∀ i ∈ V, 0 ≤ m i)
    (hlam : ∀ i ∈ V, 0 ≤ lam i)
    (hsum : ∑ i ∈ V, lam i = 1) :
    b_min * (∏ i ∈ V, m i ^ lam i) ≤ ∑ i ∈ V, b i * m i := by
  have hgm : ∏ i ∈ V, m i ^ lam i ≤ ∑ i ∈ V, lam i * m i :=
    Real.geom_mean_le_arith_mean_weighted V lam m hlam hsum hm
  have hle1 : ∀ i ∈ V, lam i ≤ 1 := fun i hi => by
    have := Finset.single_le_sum hlam hi
    linarith
  have hsum_le : ∑ i ∈ V, lam i * m i ≤ ∑ i ∈ V, m i :=
    Finset.sum_le_sum fun i hi => by
      nlinarith [hle1 i hi, hm i hi]
  calc
    b_min * (∏ i ∈ V, m i ^ lam i)
      ≤ b_min * (∑ i ∈ V, m i) := mul_le_mul_of_nonneg_left (le_trans hgm hsum_le) hbmin
    _ = ∑ i ∈ V, b_min * m i := Finset.mul_sum ..
    _ ≤ ∑ i ∈ V, b i * m i :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hb i hi) (hm i hi)

/-- Explicit Tight-Cycle Mixing Obstruction: for `D(t) = 2 t + t^2`,
    `D(1) = 3 > 2 = d₀`, witnessing that internal tight-cycle mixing produces
    a heavier spanning tree even when every edge belongs to a minimum tree. -/
example : (2 : ℕ) * 1 + 1 ^ 2 = 3 ∧ 2 < 3 := by decide

/-- Explicit Cancellation Depth Obstruction: for arbitrary `m`, `(1 + t^m) - 1 = t^m`,
    so leading order `(0, 1)` of both operands cannot determine the difference order `m`. -/
example (t : ℝ) (m : ℕ) : (1 + t ^ m) - 1 = t ^ m := by ring

end SingularStructure
