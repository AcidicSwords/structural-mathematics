import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset

/-!
# Nonlinear Positive Singularities: Super-Homogeneous Brackets & Monotone Boxes

1. `superhomogeneous_pos_poly`: `P(θ x) ≤ θ P(x)` for `θ ∈ [0, 1]`, `deg ≥ 1`, `c_r ≥ 0`.
2. `nonlinear_puiseux_bracket`: `b ≤ P(x_hi) ≤ (1 + η) b → x_hi / (1 + η) ≤ x* ≤ x_hi`.
3. `monotone_box_invariance`: Sub/supersolution invariance for coupled monotone operators `G`.
-/

open scoped BigOperators

namespace SingularStructure

variable {K : Type*} [LinearOrderedField K]

theorem superhomogeneous_pos_poly {ι : Type*} (S : Finset ι)
    (c : ι → K) (deg : ι → ℕ) {θ x : K}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hx : 0 ≤ x)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hdeg : ∀ i ∈ S, 1 ≤ deg i) :
    ∑ i ∈ S, c i * (θ * x) ^ deg i ≤ θ * ∑ i ∈ S, c i * x ^ deg i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_pow]
  have hpow : θ ^ deg i ≤ θ := by
    simpa [pow_one] using pow_le_pow_of_le_one hθ0 hθ1 (hdeg i hi)
  have hxp : 0 ≤ x ^ deg i := pow_nonneg hx _
  have h1 : θ ^ deg i * x ^ deg i ≤ θ * x ^ deg i := mul_le_mul_of_nonneg_right hpow hxp
  calc
    c i * (θ ^ deg i * x ^ deg i)
      ≤ c i * (θ * x ^ deg i) := mul_le_mul_of_nonneg_left h1 (hc i hi)
    _ = θ * (c i * x ^ deg i) := by ring

theorem nonlinear_puiseux_bracket {ι : Type*} (S : Finset ι)
    (c : ι → K) (deg : ι → ℕ) {x_hi x_star b η : K}
    (hxhi : 0 ≤ x_hi) (hxstar : 0 ≤ x_star) (hb : 0 < b) (hη : 0 ≤ η)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hdeg : ∀ i ∈ S, 1 ≤ deg i)
    (hmono : ∀ u v, 0 ≤ u → 0 ≤ v → u < v →
      (∑ i ∈ S, c i * u ^ deg i) < (∑ i ∈ S, c i * v ^ deg i))
    (hroot : ∑ i ∈ S, c i * x_star ^ deg i = b)
    (hlo : b ≤ ∑ i ∈ S, c i * x_hi ^ deg i)
    (hhi : ∑ i ∈ S, c i * x_hi ^ deg i ≤ (1 + η) * b) :
    x_hi / (1 + η) ≤ x_star ∧ x_star ≤ x_hi := by
  have h1η : 0 < 1 + η := by linarith
  have hθ0 : 0 ≤ (1 + η)⁻¹ := inv_nonneg.mpr (le_of_lt h1η)
  have hθ1 : (1 + η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hP_lo : ∑ i ∈ S, c i * ((1 + η)⁻¹ * x_hi) ^ deg i ≤ b := by
    have hsup := superhomogeneous_pos_poly S c deg hθ0 hθ1 hxhi hc hdeg
    have hmul : (1 + η)⁻¹ * ∑ i ∈ S, c i * x_hi ^ deg i ≤ (1 + η)⁻¹ * ((1 + η) * b) :=
      mul_le_mul_of_nonneg_left hhi hθ0
    have hsimp : (1 + η)⁻¹ * ((1 + η) * b) = b := by
      field_simp [ne_of_gt h1η]
    linarith
  constructor
  · by_contra hlt
    push_neg at hlt
    have hdiv : x_star < (1 + η)⁻¹ * x_hi := by
      rwa [div_eq_inv_mul] at hlt
    have hstrict := hmono x_star ((1 + η)⁻¹ * x_hi) hxstar (mul_nonneg hθ0 hxhi) hdiv
    linarith
  · by_contra hlt
    push_neg at hlt
    have hstrict := hmono x_hi x_star hxhi hxstar hlt
    linarith

theorem monotone_box_invariance {n : ℕ} (G : (Fin n → K) → (Fin n → K))
    (hG : Monotone G) {xlo xhi : Fin n → K}
    (hle : xlo ≤ xhi) (hsub : xlo ≤ G xlo) (hsup : G xhi ≤ xhi) :
    ∀ k : ℕ, G^[k] xlo ≤ G^[k + 1] xlo ∧ G^[k + 1] xlo ≤ G^[k + 1] xhi ∧ G^[k + 1] xhi ≤ G^[k] xhi := by
  intro k
  induction k with
  | zero =>
    simp only [Function.iterate_zero, Function.iterate_one, id_eq]
    exact ⟨hsub, hG hle, hsup⟩
  | succ m ih =>
    rcases ih with ⟨h1, h2, h3⟩
    simp only [Function.iterate_succ_apply']
    exact ⟨hG h1, hG h2, hG h3⟩

end SingularStructure
