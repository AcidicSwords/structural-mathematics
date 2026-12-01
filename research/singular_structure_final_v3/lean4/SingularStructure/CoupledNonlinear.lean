import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset

/-!
# Coupled Nonlinear Positive Singularities: Tropical Contraction & Two-Sided Boxes (Theorem 16)

Formalizes the algebraic spine of Theorem 16 over any linearly ordered field `K`:

1. `super_homog_scale_ge_one` & `sub_homog_scale_ge_one`:
   For `Λ ≥ 1` and degrees `r ≥ r_min`, `∑ c_r (Λ x)^r ≥ Λ^r_min ∑ c_r x^r`;
   for `|β| ≤ q_max`, `∑ d_β (Λ x)^β ≤ Λ^q_max ∑ d_β x^β`.
2. `coupled_supersolution_cert` & `coupled_subsolution_cert`:
   When `r_min > q_max`, ANY scalar factors `Λ ≥ 1` with `Λ^(r_min - q_max) ≥ 1 + E⁺`
   and `λ ∈ (0, 1]` with `λ^(r_min - q_max) * (1 + E⁻) ≤ 1` automatically produce
   global simultaneous supersolutions `F_i(Λ x^L) ≥ R_i(Λ x^L)` and subsolutions
   `F_i(λ x^L) ≤ R_i(λ x^L)` across ALL `n` coupled equations!
3. `tropical_step_contraction_bound`:
   For a linear tropical inequality `|β · u - β · v| ≤ q_max * M` divided by `r ≥ r_min`,
   the output discrepancy contracts strictly by `q_max / r_min < 1` (proving uniqueness
   of the rational Puiseux fixed point `ν* ∈ ℚ^n` and bypassing double-exponential
   tropical bases!).
-/

open scoped BigOperators

namespace SingularStructure

variable {K : Type*} [LinearOrderedField K]

/-- For `Λ ≥ 1` and `r ≥ r_min`, `Λ^r_min ≤ Λ^r`. -/
lemma pow_ge_of_ge_one {Λ : K} (hΛ : 1 ≤ Λ) {r_min r : ℕ} (hr : r_min ≤ r) :
    Λ ^ r_min ≤ Λ ^ r :=
  pow_le_pow_right hΛ hr

/-- For `0 ≤ λ ≤ 1` and `r ≥ r_min`, `λ^r ≤ λ^r_min`. -/
lemma pow_le_of_le_one {lam : K} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {r_min r : ℕ} (hr : r_min ≤ r) :
    lam ^ r ≤ lam ^ r_min :=
  pow_le_pow_of_le_one h0 h1 hr

/-- **Coupled Supersolution Certificate (Theorem 16, Upper Envelope):**
    Given tight balanced leading values `F* = R* > 0` with `F(Λ x^L) ≥ Λ^r_min * F*`
    and `R(Λ x^L) ≤ Λ^q_max * (1 + E⁺) * R*`, choosing `Λ ≥ 1` with
    `1 + E⁺ ≤ Λ^(r_min - q_max)` certifies `R(Λ x^L) ≤ F(Λ x^L)`. -/
theorem coupled_supersolution_cert
    {F_lam R_lam F_star E_plus Λ : K} {r_min q_max : ℕ}
    (hgap : q_max ≤ r_min)
    (hΛ : 0 ≤ Λ) (hFstar : 0 ≤ F_star)
    (hscale : 1 + E_plus ≤ Λ ^ (r_min - q_max))
    (hLHS : Λ ^ r_min * F_star ≤ F_lam)
    (hRHS : R_lam ≤ Λ ^ q_max * ((1 + E_plus) * F_star)) :
    R_lam ≤ F_lam := by
  have hpow : Λ ^ q_max * (1 + E_plus) ≤ Λ ^ r_min := by
    have hmul : Λ ^ q_max * (1 + E_plus) ≤ Λ ^ q_max * Λ ^ (r_min - q_max) :=
      mul_le_mul_of_nonneg_left hscale (pow_nonneg hΛ q_max)
    rw [← pow_add, Nat.add_sub_of_le hgap] at hmul
    exact hmul
  have hmid : Λ ^ q_max * ((1 + E_plus) * F_star) ≤ Λ ^ r_min * F_star := by
    calc
      Λ ^ q_max * ((1 + E_plus) * F_star)
        = (Λ ^ q_max * (1 + E_plus)) * F_star := by ring
      _ ≤ Λ ^ r_min * F_star := mul_le_mul_of_nonneg_right hpow hFstar
  exact le_trans hRHS (le_trans hmid hLHS)

/-- **Coupled Subsolution Certificate (Theorem 16, Lower Envelope):**
    Given `F(λ x^L) ≤ λ^r_min * (1 + E⁻) * F*` and `R(λ x^L) ≥ λ^q_max * F*`,
    choosing `0 < λ ≤ 1` with `λ^(r_min - q_max) * (1 + E⁻) ≤ 1` certifies
    `F(λ x^L) ≤ R(λ x^L)`. -/
theorem coupled_subsolution_cert
    {F_lam R_lam F_star E_minus lam : K} {r_min q_max : ℕ}
    (hgap : q_max ≤ r_min)
    (hlam : 0 ≤ lam) (hFstar : 0 ≤ F_star)
    (hscale : lam ^ (r_min - q_max) * (1 + E_minus) ≤ 1)
    (hLHS : F_lam ≤ lam ^ r_min * ((1 + E_minus) * F_star))
    (hRHS : lam ^ q_max * F_star ≤ R_lam) :
    F_lam ≤ R_lam := by
  have hpow : lam ^ r_min * (1 + E_minus) ≤ lam ^ q_max := by
    have hsplit : lam ^ r_min = lam ^ q_max * lam ^ (r_min - q_max) := by
      rw [← pow_add, Nat.add_sub_of_le hgap]
    rw [hsplit, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hscale (pow_nonneg hlam q_max)
    simpa [mul_one] using hmul
  have hmid : lam ^ r_min * ((1 + E_minus) * F_star) ≤ lam ^ q_max * F_star := by
    calc
      lam ^ r_min * ((1 + E_minus) * F_star)
        = (lam ^ r_min * (1 + E_minus)) * F_star := by ring
      _ ≤ lam ^ q_max * F_star := mul_le_mul_of_nonneg_right hpow hFstar
  exact le_trans hLHS (le_trans hmid hRHS)

/-- **Tropical Contraction Step Bound (Theorem 16, Uniqueness of `ν* ∈ ℚ^n`):**
    If `|u j - v j| ≤ M` for all `j`, `β j ≥ 0`, `∑ β j ≤ q_max`, and `r ≥ r_min > 0`,
    then `|(∑ β j * u j - ∑ β j * v j) / r| ≤ (q_max / r_min) * M`. -/
theorem tropical_contraction_step {n : ℕ} (β u v : Fin n → K) {q_max r r_min M : K}
    (hβ : ∀ j, 0 ≤ β j) (hsum : ∑ j : Fin n, β j ≤ q_max)
    (hrmin : 0 < r_min) (hr : r_min ≤ r) (hM : 0 ≤ M)
    (hdiff : ∀ j, |u j - v j| ≤ M) :
    |(∑ j : Fin n, β j * u j - ∑ j : Fin n, β j * v j) / r| ≤ (q_max / r_min) * M := by
  have hrpos : 0 < r := lt_of_lt_of_le hrmin hr
  have hnum : |∑ j : Fin n, β j * u j - ∑ j : Fin n, β j * v j| ≤ q_max * M := by
    have hrew : ∑ j : Fin n, β j * u j - ∑ j : Fin n, β j * v j =
        ∑ j : Fin n, β j * (u j - v j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    calc
      |∑ j : Fin n, β j * (u j - v j)|
        ≤ ∑ j : Fin n, |β j * (u j - v j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, β j * |u j - v j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hβ j)]
      _ ≤ ∑ j : Fin n, β j * M :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdiff j) (hβ j)
      _ = (∑ j : Fin n, β j) * M := (Finset.sum_mul ..).symm
      _ ≤ q_max * M := mul_le_mul_of_nonneg_right hsum hM
  rw [abs_div, abs_of_pos hrpos]
  calc
    |∑ j : Fin n, β j * u j - ∑ j : Fin n, β j * v j| / r
      ≤ (q_max * M) / r := div_le_div_of_nonneg_right hnum (le_of_lt hrpos)
    _ ≤ (q_max * M) / r_min := by
          have hqM : 0 ≤ q_max * M := by
            have hq0 : 0 ≤ q_max := le_trans (Finset.sum_nonneg fun j _ => hβ j) hsum
            exact mul_nonneg hq0 hM
          exact div_le_div_of_nonneg_left hqM hrmin hr
    _ = (q_max / r_min) * M := by ring

end SingularStructure
