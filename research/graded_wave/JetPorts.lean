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
    have hz : w i * (x i)^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun j => w j * (x j)^2)
        (fun j _ => mul_nonneg (hw j).le (sq_nonneg (x j)))).mp h i
        (Finset.mem_univ i)
    by_cases hzero : x i = 0
    · exact hzero
    · have hp : 0 < w i * (x i)^2 :=
        mul_pos (hw i) (sq_pos_of_ne_zero hzero)
      exact False.elim ((ne_of_gt hp) hz)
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


/-- JP.06: on a full linear family zero status is determined by J exactly
    when its kernel lies in the target kernel. This does not extend to
    nonlinear source promises without a separate argument. -/
theorem zero_status_iff_kernel {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (J : V →ₗ[K] W) (ell : V →ₗ[K] K) :
    (∀ x y : V, J x = J y → (ell x = 0 ↔ ell y = 0)) ↔
      LinearMap.ker J ≤ LinearMap.ker ell := by
  constructor
  · intro h x hx
    change J x = 0 at hx
    change ell x = 0
    have hz : J x = J 0 := by simpa using hx
    exact (h x 0 hz).mpr (map_zero ell)
  · intro h x y hxy
    have hm : x - y ∈ LinearMap.ker J := by
      change J (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have ht := h hm
    change ell (x - y) = 0 at ht
    rw [map_sub] at ht
    rw [sub_eq_zero.mp ht]

/-- JP.06/09: identical support of nonnegative generators preserves zero
    of all nonnegative mixtures. The existence of a separating surrogate
    and the copy-map rigidity arguments are separate obligations. -/
theorem same_nonnegative_support {ι : Type*} [Fintype ι]
    (v w c : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, 0 ≤ c i) (hs : ∀ i, v i = 0 ↔ w i = 0) :
    (∑ i, c i * v i) = 0 ↔ (∑ i, c i * w i) = 0 := by
  classical
  have h1 := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i => c i * v i) (fun i _ => mul_nonneg (hc i) (hv i))
  have h2 := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i => c i * w i) (fun i _ => mul_nonneg (hc i) (hw i))
  constructor
  · intro h
    apply h2.mpr
    intro i hi
    rcases mul_eq_zero.mp (h1.mp h i hi) with hzero | hzero
    · simp [hzero]
    · simp [(hs i).mp hzero]
  · intro h
    apply h1.mpr
    intro i hi
    rcases mul_eq_zero.mp (h2.mp h i hi) with hzero | hzero
    · simp [hzero]
    · simp [(hs i).mpr hzero]

#print axioms zero_status_iff_kernel
#print axioms same_nonnegative_support

end SpectralCertificates.JetPorts
