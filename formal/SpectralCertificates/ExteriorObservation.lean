import SpectralCertificates.SpectralEnvelope
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset

/-! The compound matrix on increasing selections, from determinants of actual minors. -/

namespace SpectralCertificates.ExteriorObservation

open Matrix Polynomial
variable {R : Type*} [CommRing R] {d k : ℕ}

abbrev Selection (d k : ℕ) := {S : Finset (Fin d) // S.card = k}

def index (S : Selection d k) : Fin k ↪o Fin d := S.val.orderEmbOfFin S.property

/-- Each entry is the determinant on the two actual increasing index lists. -/
def compound (k : ℕ) (A : Matrix (Fin d) (Fin d) R) :
    Matrix (Selection d k) (Selection d k) R :=
  fun I J => (A.submatrix (index I) (index J)).det

theorem dimension (d k : ℕ) : Fintype.card (Selection d k) = d.choose k := by
  simp [Selection, Fintype.card_finset_len]

private def principal (A : Matrix (Fin d) (Fin d) R) (S : Finset (Fin d)) : R :=
  (A.submatrix (fun i : S => (i : Fin d)) (fun j : S => (j : Fin d))).det

/-- The untouched identity rows complete a principal submatrix to a
block-triangular matrix with an identity complementary block. -/
private theorem completed_minor (A : Matrix (Fin d) (Fin d) R) (S : Finset (Fin d)) :
    Matrix.det (S.piecewise A (1 : Matrix (Fin d) (Fin d) R)) = principal A S := by
  classical
  let e := Equiv.sumCompl (fun i : Fin d => i ∈ S)
  let M : Matrix (Fin d) (Fin d) R := S.piecewise A (1 : Matrix (Fin d) (Fin d) R)
  let P := A.submatrix (fun i : S => (i : Fin d)) (fun j : S => (j : Fin d))
  let B := A.submatrix (fun i : S => (i : Fin d)) (fun j : {j : Fin d // j ∉ S} => (j : Fin d))
  have blocks : M.submatrix e e = Matrix.fromBlocks P B 0 1 := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simp [M,e,P,Matrix.submatrix_apply,Finset.piecewise,i.property]
    · simp [M,e,B,Matrix.submatrix_apply,Finset.piecewise,i.property]
    · have ne : (i : Fin d) ≠ j := fun h => i.property (h ▸ j.property)
      simp [M,e,Matrix.submatrix_apply,Finset.piecewise,i.property,Matrix.one_apply,ne]
    · simp [M,e,Matrix.submatrix_apply,Finset.piecewise,i.property,Matrix.one_apply,Subtype.ext_iff]
  change M.det = P.det
  rw [← Matrix.det_submatrix_equiv_self e M, blocks, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

private theorem det_expansion (A : Matrix (Fin d) (Fin d) R) (t : R) :
    (1+t • A).det = ∑ S : Finset (Fin d), t^S.card * principal A S := by
  classical
  let F := (Matrix.detRowAlternating : (Fin d → R) [⋀^Fin d]→ₗ[R] R).toMultilinearMap
  rw [add_comm]
  change F (t • A + (1 : Matrix (Fin d) (Fin d) R)) = _
  rw [F.map_add_univ]
  apply Finset.sum_congr rfl
  intro S _
  let N : Matrix (Fin d) (Fin d) R := S.piecewise A (1 : Matrix (Fin d) (Fin d) R)
  have factored : S.piecewise (t • A) (1 : Matrix (Fin d) (Fin d) R) =
      Matrix.of (fun i j => (if i ∈ S then t else 1) * N i j) := by
    ext i j
    by_cases hi : i ∈ S <;> simp [N,Finset.piecewise,hi]
  change Matrix.det (S.piecewise (t • A) (1 : Matrix (Fin d) (Fin d) R)) = _
  rw [factored, Matrix.det_mul_column, Fintype.prod_ite_mem, Finset.prod_const, completed_minor]

private noncomputable def positivePolynomial (A : Matrix (Fin d) (Fin d) R) : R[X] :=
  (1+(X : R[X]) • A.map C).det

private theorem positive_coeff (A : Matrix (Fin d) (Fin d) R) (k : ℕ) :
    (positivePolynomial A).coeff k = ∑ S : Selection d k, principal A S.val := by
  classical
  have term (S : Finset (Fin d)) :
      ((X : R[X])^S.card * principal (A.map C) S).coeff k =
        if S.card = k then principal A S else 0 := by
    have mapped : principal (A.map C) S = C (principal A S) :=
      (RingHom.map_det C (A.submatrix (fun i : S => (i : Fin d)) (fun j : S => (j : Fin d)))).symm
    rw [mapped, mul_comm, coeff_C_mul_X_pow]
    simp [eq_comm]
  simp only [positivePolynomial,det_expansion,Polynomial.finset_sum_coeff,term]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

private theorem positive_top (A : Matrix (Fin d) (Fin d) R) :
    (positivePolynomial A).coeff d = A.det := by
  classical
  let U : Selection d d := ⟨Finset.univ, by simp⟩
  have eq (S : Selection d d) : S = U := by
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [S.property]
  rw [positive_coeff, Finset.sum_eq_single U]
  · let e : ((Finset.univ : Finset (Fin d)) : Type) ≃ Fin d :=
      Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun i => ⟨⟨i,Finset.mem_univ i⟩,rfl⟩⟩
    exact Matrix.det_submatrix_equiv_self e A
  · intro S _ h
    exact (h (eq S)).elim
  · simp

private theorem ordered_principal (A : Matrix (Fin d) (Fin d) R) (S : Selection d k) :
    (A.submatrix (index S) (index S)).det = principal A S.val :=
  Matrix.det_submatrix_equiv_self (S.val.orderIsoOfFin S.property).toEquiv
    (A.submatrix (fun i : S.val => (i : Fin d)) (fun j : S.val => (j : Fin d)))

/-- Rectangular Cauchy–Binet over any commutative ring. We compare the top
coefficient of det(1+tMN) and det(1+tNM), then expand the latter in principal
minors and factor the selected square products. -/
theorem cauchy_binet (M : Matrix (Fin k) (Fin d) R) (N : Matrix (Fin d) (Fin k) R) :
    (M*N).det = ∑ S : Selection d k,
      (M.submatrix id (index S)).det * (N.submatrix (index S) id).det := by
  have sylvester : positivePolynomial (M*N) = positivePolynomial (N*M) := by
    have eq := Matrix.det_one_add_mul_comm ((X : R[X]) • M.map C) (N.map C)
    simpa only [positivePolynomial, Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul] using eq
  rw [← positive_top (M*N), sylvester, positive_coeff]
  apply Finset.sum_congr rfl
  intro S _
  rw [← ordered_principal]
  have split : (N*M).submatrix (index S) (index S) =
      N.submatrix (index S) id * M.submatrix id (index S) := by ext i j; rfl
  rw [split, Matrix.det_mul, mul_comm]

theorem compound_mul (A B : Matrix (Fin d) (Fin d) R) (k : ℕ) :
    compound k (A*B) = compound k A * compound k B := by
  apply Matrix.ext
  intro I J
  let M := A.submatrix (index I) id
  let N := B.submatrix id (index J)
  have split : (A*B).submatrix (index I) (index J) = M*N := by ext i j; rfl
  change ((A*B).submatrix (index I) (index J)).det = _
  rw [split]
  exact cauchy_binet M N

theorem compound_one (k : ℕ) : compound k (1 : Matrix (Fin d) (Fin d) R) = 1 := by
  classical
  apply Matrix.ext
  intro I J
  rw [Matrix.one_apply]
  change ((1 : Matrix (Fin d) (Fin d) R).submatrix (index I) (index J)).det = _
  by_cases h : I = J
  · subst J
    rw [if_pos rfl, Matrix.submatrix_one _ (index I).injective, Matrix.det_one]
  · rw [if_neg h]
    have missing : ¬ I.val ⊆ J.val := fun sub =>
      h (Subtype.ext (Finset.eq_of_subset_of_card_le sub (by simp [I.property,J.property])))
    obtain ⟨a,ha,absent⟩ := Finset.not_subset.mp missing
    obtain ⟨i,classified⟩ := (I.val.orderIsoOfFin I.property).surjective ⟨a,ha⟩
    have ai : index I i = a := congrArg Subtype.val classified
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have ne : index I i ≠ index J j := fun eq =>
      absent ((ai ▸ eq.symm) ▸ J.val.orderEmbOfFin_mem J.property j)
    exact Matrix.one_apply_ne ne

/-- The exterior observation of every word is the product in its original
chronological order, also for the empty word and exterior degrees zero or above d. -/
theorem compound_word {ι : Type*} (A : ι → Matrix (Fin d) (Fin d) R) (k : ℕ) (w : List ι) :
    (w.map (fun a => compound k (A a))).prod = compound k ((w.map A).prod) := by
  induction w with
  | nil => simp [compound_one]
  | cons i w ih => simp [ih, compound_mul]

/-- The trace of the increasing-minor matrix is the signed *actual*
characteristic coefficient, with no assumption on the characteristic. -/
theorem trace_coefficient [Nontrivial R] (A : Matrix (Fin d) (Fin d) R) (k : ℕ) (hk : k ≤ d) :
    (compound k A).trace = (-1:R)^k * A.charpoly.coeff (d-k) := by
  have positive : A.charpolyRev = positivePolynomial (-A) := by
    change (1 - (X : R[X]) • A.map C).det = (1 + (X : R[X]) • (-A).map C).det
    rw [show (-A).map C = -(A.map C) from by ext; simp, smul_neg, sub_eq_add_neg]
  have rev : A.charpolyRev.coeff k = A.charpoly.coeff (d-k) := by
    rw [← A.reverse_charpoly, coeff_reverse, A.charpoly_natDegree_eq_dim, Fintype.card_fin,
      revAt_le hk]
  rw [← rev, positive, positive_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  change (A.submatrix (index S) (index S)).det = (-1:R)^k * principal (-A) S.val
  rw [ordered_principal]
  let M := A.submatrix (fun i : S.val => (i : Fin d)) (fun j : S.val => (j : Fin d))
  change M.det = (-1:R)^k * (-M).det
  rw [Matrix.det_neg,
    Fintype.card_coe, S.property, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The trace of the product of the exterior *letters* recovers the signed
coefficient of the product of the original letters. -/
theorem word_trace_coefficient [Nontrivial R] {ι : Type*} (A : ι → Matrix (Fin d) (Fin d) R)
    (k : ℕ) (hk : k ≤ d) (w : List ι) :
    ((w.map (fun a => compound k (A a))).prod).trace =
      (-1:R)^k * (w.map A).prod.charpoly.coeff (d-k) := by
  rw [compound_word, trace_coefficient _ k hk]

private theorem scale_charge {s : ℕ} (q : Fin s → ℝ) (r : ℝ) (w : List (Fin s)) :
    CriticalRate.charge (fun i => r*q i) w = r*CriticalRate.charge q w := by
  induction w with
  | nil => simp [CriticalRate.charge]
  | cons a w ih => change r*q a+CriticalRate.charge _ w = r*(q a+CriticalRate.charge q w)
                   rw [ih,mul_add]

/-- At *every* prime, the short ordinary traces in all actual exterior degrees
at weights kq give exactly the full real source-admission criterion. -/
theorem exterior_halfspaces {s : ℕ} (A : Fin s → CriticalRate.Mat d) (p : ℕ)
    [Fact p.Prime] (q : Fin s → ℝ) :
    CriticalRate.VectorAdmitted A p q ↔
      ∀ w : List (Fin s), 0 < w.length → w.length ≤ d^2 → ∀ k : ℕ, 0 < k → k ≤ d →
        ((w.map (fun a => compound k (A a))).prod).trace ≠ 0 →
        CriticalRate.charge (fun a => (k : ℝ)*q a) w ≤
          (padicValRat p ((w.map (fun a => compound k (A a))).prod).trace : ℝ) := by
  have signOrder (k : ℕ) {x : ℚ} (nz : x ≠ 0) :
      padicValRat p ((-1:ℚ)^k*x) = padicValRat p x := by
    rw [padicValRat.mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) nz,
      padicValRat.pow (neg_ne_zero.mpr one_ne_zero), padicValRat.neg, padicValRat.one]
    simp
  rw [SpectralEnvelope.spectral_halfspaces]
  constructor
  · intro test w lo hi k kp kd nz
    rw [word_trace_coefficient A k kd w] at nz ⊢
    have cnz := right_ne_zero_of_mul nz
    rw [scale_charge, signOrder k cnz]
    have bound := (le_div_iff₀ (show 0 < (k:ℝ) by exact_mod_cast kp)).1 (test w lo hi k kp kd cnz)
    simpa [mul_comm] using bound
  · intro test w lo hi k kp kd nz
    have signal : ((w.map (fun a => compound k (A a))).prod).trace ≠ 0 := by
      rw [word_trace_coefficient A k kd w]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) nz
    have bound := test w lo hi k kp kd signal
    rw [scale_charge,word_trace_coefficient A k kd w,signOrder k nz] at bound
    apply (le_div_iff₀ (show 0 < (k:ℝ) by exact_mod_cast kp)).2
    simpa [mul_comm] using bound

end SpectralCertificates.ExteriorObservation
