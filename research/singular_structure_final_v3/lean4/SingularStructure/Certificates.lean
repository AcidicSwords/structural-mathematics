import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic

/-!
# Sharpened Finite-Range Certificates, Multivariate Bounds & Resolvent Jumps

Proves:
1. **Positive Polynomial Tail Bound (`pos_poly_tail_le`)**:
   If a polynomial `P(t) = p₀ t^α + ∑_{γ ∈ S} p_γ t^γ` has nonnegative coefficients
   and every tail exponent satisfies `γ ≥ α + g`, then for all `0 < t ≤ h`:
     `P(t) ≤ p₀ t^α * (1 + E * (t / h)^g)` where `E = P(h) / (p₀ h^α) - 1`.
2. **Sharpened Two-Sided Ratio Certificate (`sharpened_ratio_bounds`)**:
   Applies `pos_poly_tail_le` to numerator `N` (gap `g_N`) and denominator `D` (gap `g_D`)
   to bracket `N(t) / D(t)` over the entire interval `(0, h]`.
3. **Global Multivariate Upper Bound (`global_multivariate_bound`)**:
   From vertexwise monomial domination `x^α ≤ x^(β*) * M^δ` and `D(x) ≥ d_min * x^(β*)`,
   derives `N(x) / D(x) ≤ (N(1) / d_min) * M^δ`.
4. **Positive Resolvent Difference Identity (`resolvent_diff_identity`)**:
   For invertible matrices `A₁, A₂`, `A₁⁻¹ - A₂⁻¹ = A₁⁻¹ (A₂ - A₁) A₂⁻¹`.
-/

open scoped BigOperators

namespace SingularStructure

variable {K : Type*} [LinearOrderedField K]

/-- Core monotone power inequality for `0 < t ≤ h` and `γ ≥ α + g`:
    `t^(γ - α) ≤ h^(γ - α) * (t / h)^g`. -/
lemma pow_ratio_le_gap {t h : K} (ht : 0 < t) (hh : 0 < h) (hth : t ≤ h)
    {α g γ : ℕ} (hγ : α + g ≤ γ) :
    t ^ (γ - α) ≤ h ^ (γ - α) * (t / h) ^ g := by
  have hth1 : t / h ≤ 1 := (div_le_one hh).mpr hth
  have hth0 : 0 ≤ t / h := div_nonneg (le_of_lt ht) (le_of_lt hh)
  have hle : g ≤ γ - α := Nat.le_sub_of_add_le' hγ
  have hpow : (t / h) ^ (γ - α) ≤ (t / h) ^ g := pow_le_pow_of_le_one hth0 hth1 hle
  have heq : t ^ (γ - α) = h ^ (γ - α) * (t / h) ^ (γ - α) := by
    rw [div_pow]
    have hne : h ^ (γ - α) ≠ 0 := pow_ne_zero _ (ne_of_gt hh)
    field_simp [hne]
  rw [heq]
  exact mul_le_mul_of_nonneg_left hpow (pow_nonneg (le_of_lt hh) _)

/-- Exact Positive Polynomial Tail Certificate with Sub-Leading Gap `g`. -/
theorem pos_poly_tail_le {ι : Type*} (S : Finset ι)
    (c : ι → K) (e : ι → ℕ) (p₀ t h : K) (α g : ℕ)
    (hp₀ : 0 < p₀) (ht : 0 < t) (hh : 0 < h) (hth : t ≤ h)
    (hc : ∀ i ∈ S, 0 ≤ c i) (he : ∀ i ∈ S, α + g ≤ e i) :
    let tail_t := ∑ i ∈ S, c i * t ^ e i
    let tail_h := ∑ i ∈ S, c i * h ^ e i
    let E := tail_h / (p₀ * h ^ α)
    p₀ * t ^ α ≤ p₀ * t ^ α + tail_t ∧
    p₀ * t ^ α + tail_t ≤ p₀ * t ^ α * (1 + E * (t / h) ^ g) := by
  intro tail_t tail_h E
  have htail_nonneg : 0 ≤ tail_t :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (pow_nonneg (le_of_lt ht) _)
  constructor
  · linarith
  · have hbound : tail_t ≤ (t / h) ^ α * (t / h) ^ g * tail_h := by
      dsimp only [tail_t, tail_h]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hαle : α ≤ e i := le_trans (Nat.le_add_right α g) (he i hi)
      have hsplit_t : t ^ e i = t ^ α * t ^ (e i - α) := by
        rw [← pow_add, Nat.add_sub_of_le hαle]
      have hsplit_h : h ^ e i = h ^ α * h ^ (e i - α) := by
        rw [← pow_add, Nat.add_sub_of_le hαle]
      have hstep := pow_ratio_le_gap ht hh hth (he i hi)
      have h1 : t ^ α * t ^ (e i - α) ≤ t ^ α * (h ^ (e i - α) * (t / h) ^ g) :=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg (le_of_lt ht) _)
      have h2 : t ^ α * (h ^ (e i - α) * (t / h) ^ g) =
          (t / h) ^ α * (t / h) ^ g * (h ^ α * h ^ (e i - α)) := by
        rw [div_pow]
        have hne : h ^ α ≠ 0 := pow_ne_zero α (ne_of_gt hh)
        field_simp [hne]
      rw [hsplit_t, hsplit_h]
      calc
        c i * (t ^ α * t ^ (e i - α))
          ≤ c i * (t ^ α * (h ^ (e i - α) * (t / h) ^ g)) :=
            mul_le_mul_of_nonneg_left h1 (hc i hi)
        _ = (t / h) ^ α * (t / h) ^ g * (c i * (h ^ α * h ^ (e i - α))) := by
            rw [h2]; ring
    have hrhs : p₀ * t ^ α * (1 + E * (t / h) ^ g) =
        p₀ * t ^ α + (t / h) ^ α * (t / h) ^ g * tail_h := by
      dsimp only [E]
      rw [div_pow]
      have hne : p₀ * h ^ α ≠ 0 := mul_ne_zero (ne_of_gt hp₀) (pow_ne_zero α (ne_of_gt hh))
      field_simp [hne]
      ring
    linarith

/-- Two-Sided Sharpened Ratio Certificate:
    given `D₀ ≤ D ≤ D₀ * (1 + r_D)` and `N₀ ≤ N ≤ N₀ * (1 + r_N)` with `D₀ > 0`, `N₀ ≥ 0`,
    `r_D ≥ 0`, `r_N ≥ 0`, we have
      `(1 / (1 + r_D)) * (N₀ / D₀) ≤ N / D ≤ (1 + r_N) * (N₀ / D₀)`. -/
theorem sharpened_ratio_bounds {N N₀ D D₀ rN rD : K}
    (hD₀ : 0 < D₀) (hN₀ : 0 ≤ N₀) (hrD : 0 ≤ rD) (hrN : 0 ≤ rN)
    (hDlo : D₀ ≤ D) (hDhi : D ≤ D₀ * (1 + rD))
    (hNlo : N₀ ≤ N) (hNhi : N ≤ N₀ * (1 + rN)) :
    (1 / (1 + rD)) * (N₀ / D₀) ≤ N / D ∧ N / D ≤ (1 + rN) * (N₀ / D₀) := by
  have hDpos : 0 < D := lt_of_lt_of_le hD₀ hDlo
  have h1rD : 0 < 1 + rD := by linarith
  constructor
  · have h1 : N₀ / (D₀ * (1 + rD)) ≤ N / D := by
      rw [div_le_div_iff (mul_pos hD₀ h1rD) hDpos]
      calc
        N₀ * D ≤ N₀ * (D₀ * (1 + rD)) := mul_le_mul_of_nonneg_left hDhi hN₀
        _ ≤ N * (D₀ * (1 + rD)) := mul_le_mul_of_nonneg_right hNlo (le_of_lt (mul_pos hD₀ h1rD))
    have h2 : (1 / (1 + rD)) * (N₀ / D₀) = N₀ / (D₀ * (1 + rD)) := by
      field_simp [ne_of_gt hD₀, ne_of_gt h1rD]
    linarith
  · have h1 : N / D ≤ (N₀ * (1 + rN)) / D₀ := by
      rw [div_le_div_iff hDpos hD₀]
      calc
        N * D₀ ≤ (N₀ * (1 + rN)) * D₀ := mul_le_mul_of_nonneg_right hNhi (le_of_lt hD₀)
        _ ≤ (N₀ * (1 + rN)) * D := mul_le_mul_of_nonneg_left hDlo (mul_nonneg hN₀ (by linarith))
    have h2 : (N₀ * (1 + rN)) / D₀ = (1 + rN) * (N₀ / D₀) := by
      field_simp [ne_of_gt hD₀]
    linarith

/-- Global Multivariate Upper Bound (Theorem 5):
    if every numerator term satisfies `monoN i ≤ dom * M_pow` and `D ≥ d_min * dom > 0`,
    then `(∑ c_i * monoN i) / D ≤ ((∑ c_i) / d_min) * M_pow`. -/
theorem global_multivariate_bound {ι : Type*} (U : Finset ι)
    (c monoN : ι → K) (D dom d_min M_pow : K)
    (hc : ∀ i ∈ U, 0 ≤ c i) (hdom : 0 < dom) (hdmin : 0 < d_min)
    (hM : 0 ≤ M_pow) (hD : d_min * dom ≤ D)
    (hmono : ∀ i ∈ U, monoN i ≤ dom * M_pow) :
    (∑ i ∈ U, c i * monoN i) / D ≤ ((∑ i ∈ U, c i) / d_min) * M_pow := by
  have hDpos : 0 < D := lt_of_lt_of_le (mul_pos hdmin hdom) hD
  have hnum : ∑ i ∈ U, c i * monoN i ≤ (∑ i ∈ U, c i) * (dom * M_pow) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmono i hi) (hc i hi)
  have hsum_nn : 0 ≤ ∑ i ∈ U, c i := Finset.sum_nonneg hc
  have h1 : (∑ i ∈ U, c i * monoN i) / D ≤ ((∑ i ∈ U, c i) * (dom * M_pow)) / (d_min * dom) := by
    rw [div_le_div_iff hDpos (mul_pos hdmin hdom)]
    calc
      (∑ i ∈ U, c i * monoN i) * (d_min * dom)
        ≤ ((∑ i ∈ U, c i) * (dom * M_pow)) * (d_min * dom) :=
          mul_le_mul_of_nonneg_right hnum (le_of_lt (mul_pos hdmin hdom))
      _ ≤ ((∑ i ∈ U, c i) * (dom * M_pow)) * D :=
          mul_le_mul_of_nonneg_left hD (mul_nonneg hsum_nn (mul_nonneg (le_of_lt hdom) hM))
  have h2 : ((∑ i ∈ U, c i) * (dom * M_pow)) / (d_min * dom) =
      ((∑ i ∈ U, c i) / d_min) * M_pow := by
    field_simp [ne_of_gt hdmin, ne_of_gt hdom]
  linarith

/-- Exact Positive Resolvent Difference Identity over any ring of matrices:
    `A₁⁻¹ - A₂⁻¹ = A₁⁻¹ * (A₂ - A₁) * A₂⁻¹`. -/
theorem resolvent_diff_identity {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (A₁ A₂ A₁inv A₂inv : Matrix n n R)
    (h₁ : A₁inv * A₁ = 1) (h₂ : A₂ * A₂inv = 1) :
    A₁inv - A₂inv = A₁inv * (A₂ - A₁) * A₂inv := by
  calc
    A₁inv * (A₂ - A₁) * A₂inv
      = A₁inv * A₂ * A₂inv - A₁inv * A₁ * A₂inv := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = A₁inv * (A₂ * A₂inv) - (A₁inv * A₁) * A₂inv := by
          rw [Matrix.mul_assoc]
    _ = A₁inv * 1 - 1 * A₂inv := by rw [h₁, h₂]
    _ = A₁inv - A₂inv := by simp

end SingularStructure
