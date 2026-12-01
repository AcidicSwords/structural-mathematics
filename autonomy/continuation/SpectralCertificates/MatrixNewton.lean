import SpectralCertificates.SpectralWords
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Newton identities for the original matrix and the short ordinary-trace criterion. -/

namespace SpectralCertificates.MatrixNewton

open Matrix Polynomial

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The determinant's columnwise product rule, before specializing to the
reverse characteristic pencil. -/
private theorem derivative_det (M : Matrix (Fin d) (Fin d) R[X]) :
    derivative M.det = ∑ i, (M.updateCol i (fun j => derivative (M j i))).det := by
  classical
  have dp (f : Fin d → R[X]) : derivative (∏ j, f j) =
      ∑ i, (∏ j ∈ Finset.univ.erase i, f j) * derivative (f i) :=
    Polynomial.derivative_prod (s := (Finset.univ : Finset (Fin d)).val) (f := f)
  simp only [Matrix.det_apply, map_sum, Units.smul_def, map_zsmul, dp, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [Matrix.updateCol_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Matrix.updateCol_ne (Finset.mem_erase.mp hj).1]

private theorem derivative_reverse (A : Matrix (Fin d) (Fin d) R) :
    derivative A.charpolyRev =
      -((1 - (X : R[X]) • A.map C).adjugate * A.map C).trace := by
  let M : Matrix (Fin d) (Fin d) R[X] := 1 - (X : R[X]) • A.map C
  change derivative M.det = -(M.adjugate * A.map C).trace
  rw [derivative_det, Matrix.trace, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  change (∑ j, M.adjugate i j * derivative (M j i)) =
    -(∑ j, M.adjugate i j * C (A j i))
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have deriv : derivative (M j i) = -C (A j i) := by
    by_cases h : j=i <;> simp [M, Matrix.one_apply, h, derivative_mul]
  rw [deriv, mul_neg]

private theorem reverse_newton (A : Matrix (Fin d) (Fin d) R) (k : ℕ) :
    (k : R) * A.charpolyRev.coeff k =
      -(∑ j ∈ Finset.range k, A.charpolyRev.coeff j * (A^(k-j)).trace) := by
  let M : Matrix (Fin d) (Fin d) R[X] := 1 - (X : R[X]) • A.map C
  let B := matPolyEquiv M.adjugate
  let c := A.charpolyRev
  let g := algebraMap R (Matrix (Fin d) (Fin d) R)
  have rel : B - (B * C A) * X = c.map g := by
    have adj := congrArg matPolyEquiv (Matrix.adjugate_mul M)
    simp only [map_mul, matPolyEquiv_smul_one] at adj
    simpa only [M, map_sub, map_one, matPolyEquiv_map_smul, map_X, matPolyEquiv_map_C,
      Polynomial.X_mul, mul_sub, mul_one, mul_assoc, B, c, g, Matrix.charpolyRev] using adj
  have expansion (n : ℕ) :
      B.coeff n = ∑ j ∈ Finset.range (n+1), c.coeff j • A^(n-j) := by
    induction n with
    | zero =>
      have eq := congrArg (fun P : (Matrix (Fin d) (Fin d) R)[X] => P.coeff 0) rel
      simpa [g, Algebra.algebraMap_eq_smul_one] using eq
    | succ n ih =>
      have eq := congrArg (fun P : (Matrix (Fin d) (Fin d) R)[X] => P.coeff (n+1)) rel
      simp only [coeff_sub, coeff_mul_X, coeff_mul_C, coeff_map, g,
        Algebra.algebraMap_eq_smul_one] at eq
      rw [sub_eq_iff_eq_add.mp eq, Finset.sum_range_succ, Nat.sub_self, pow_zero, add_comm,
        ih, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have ex : n+1-j=n-j+1 := by have := Finset.mem_range.mp hj; omega
      rw [ex, pow_succ, smul_mul_assoc]
  have trcoeff (N : Matrix (Fin d) (Fin d) R[X]) (n : ℕ) :
      N.trace.coeff n = ((matPolyEquiv N).coeff n).trace := by
    simp [Matrix.trace, Polynomial.finset_sum_coeff, matPolyEquiv_coeff_apply]
  cases k with
  | zero => simp
  | succ n =>
    have diff := congrArg (fun P : R[X] => P.coeff n) (derivative_reverse A)
    simp only [coeff_derivative, coeff_neg, trcoeff, map_mul, matPolyEquiv_map_C,
      coeff_mul_C] at diff
    change (A.charpolyRev.coeff (n+1)) * (n+1) = -(B.coeff n*A).trace at diff
    rw [mul_comm] at diff
    push_cast
    rw [diff, expansion, Finset.sum_mul, Matrix.trace_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have ex : n+1-j=n-j+1 := by have := Finset.mem_range.mp hj; omega
    rw [ex, pow_succ, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]

/-- Integral Newton identity for an actual matrix. With the signed
characteristic coefficients all summands appear under one minus sign.
No division by an index or determinant is used. -/
theorem coefficient_trace_sum [Nontrivial R] (A : Matrix (Fin d) (Fin d) R)
    (k : ℕ) (hk : k ≤ d) :
    (k : R) * A.charpoly.coeff (d-k) =
      -(∑ j ∈ Finset.range k, A.charpoly.coeff (d-j) * (A^(k-j)).trace) := by
  have rev (j : ℕ) (hj : j ≤ d) : A.charpolyRev.coeff j = A.charpoly.coeff (d-j) := by
    rw [← A.reverse_charpoly, coeff_reverse, A.charpoly_natDegree_eq_dim, Fintype.card_fin,
      revAt_le hj]
  rw [← rev k hk, reverse_newton]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [rev j ((Finset.mem_range.mp hj).le.trans hk)]

variable {K ι : Type*} [Field K]

/-- If all indices through d may be canceled, the first d ordinary trace
powers detect nilpotence exactly. In dimension zero the existential is empty. -/
theorem trace_power_iff (A : Matrix (Fin d) (Fin d) K)
    (regular : ∀ k : ℕ, 0 < k → k ≤ d → (k : K) ≠ 0) :
    (∃ i : ℕ, 0 < i ∧ i ≤ d ∧ (A^i).trace ≠ 0) ↔ ¬ IsNilpotent A := by
  classical
  constructor
  · rintro ⟨i, hi, _, nz⟩ nil
    exact nz (Matrix.isNilpotent_trace_of_isNilpotent (nil.pow_of_pos hi.ne')).eq_zero
  · intro live
    by_contra! h
    obtain ⟨j,hj,nz⟩ := (SpectralWords.lower_coefficient_iff A).2 live
    let k := d-j
    have hk : 0 < k := Nat.sub_pos_of_lt hj
    have kd : k ≤ d := Nat.sub_le _ _
    have eq := coefficient_trace_sum A k kd
    have sum0 : (∑ i ∈ Finset.range k, A.charpoly.coeff (d-i) * (A^(k-i)).trace) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [h _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)) ((Nat.sub_le _ _).trans kd), mul_zero]
    rw [sum0, neg_zero] at eq
    have cj := (mul_eq_zero.mp eq).resolve_left (regular k hk kd)
    exact nz ((show d-k=j by dsimp [k]; omega) ▸ cj)

/-- The cancellation hypothesis is explicit in all characteristics covered by
the ordinary-trace criterion, including characteristic zero. -/
theorem trace_power_of_large_characteristic (p : ℕ) [CharP K p] (hd : p = 0 ∨ d < p)
    (A : Matrix (Fin d) (Fin d) K) :
    (∃ i : ℕ, 0 < i ∧ i ≤ d ∧ (A^i).trace ≠ 0) ↔ ¬ IsNilpotent A := by
  apply trace_power_iff
  intro k hk kd eq
  have dv := (CharP.cast_eq_zero_iff K p k).1 eq
  rcases hd with rfl | hp
  · exact hk.ne' (zero_dvd_iff.mp dv)
  · exact (not_le_of_gt (kd.trans_lt hp)) (Nat.le_of_dvd hk dv)

/-- A non-jointly-nilpotent family has an actual nonempty ordinary-trace witness
of length at most d² in characteristic zero or characteristic greater than d. -/
theorem short_trace_iff (p : ℕ) [CharP K p] (hp : p = 0 ∨ d < p)
    (A : ι → Matrix (Fin d) (Fin d) K) :
    (¬ ∃ N : ℕ, ∀ w : List ι, N ≤ w.length → (w.map A).prod = 0) ↔
      ∃ w : List ι, 0 < w.length ∧ w.length ≤ d^2 ∧ (w.map A).prod.trace ≠ 0 := by
  rw [SpectralWords.short_spectral_word]
  constructor
  · rintro ⟨w,positive,_,coeff⟩
    obtain ⟨i,hi,_,trace⟩ := (trace_power_of_large_characteristic p hp _).2
      ((SpectralWords.lower_coefficient_iff _).1 coeff)
    apply SpectralWords.WordHorizon.short_matrix_trace K A
    refine ⟨(List.replicate i w).flatten, ?_, ?_⟩
    · simpa [List.length_flatten] using Nat.mul_pos hi positive
    · simpa [List.map_flatten, List.prod_flatten] using trace
  · rintro ⟨w,hw,horizon,signal⟩
    exact ⟨w,hw,horizon,(SpectralWords.lower_coefficient_iff _).2 fun nil =>
      signal (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero⟩

end SpectralCertificates.MatrixNewton
