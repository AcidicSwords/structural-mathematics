import SpectralCertificates.IntegralProbes

/-! A quadratic rank condenser giving optimal integral rank-two probes in every width. -/

namespace SpectralCertificates.PolynomialProbes

noncomputable section

open Matrix Polynomial
open scoped BigOperators Polynomial

variable {F : Type*} [Field F]

def top (x : Fin 4 → F) : F[X] := C (x 0)*(X+X^2)-C (x 1)*X^2-C (x 3)
def bottom (x : Fin 4 → F) : F[X] := -C (x 1)+C (x 2)*X^2+C (x 3)*X
def wedge (x y : Fin 4 → F) (i j : Fin 4) : F := x i*y j-x j*y i

private def quartic (a b c d e : F) : F[X] :=
  C a+C b*X+C c*X^2+C d*X^3+C e*X^4

private theorem quartic_zero {a b c d e : F} (h : quartic a b c d e = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  have hc (k : ℕ) := congrArg (fun S : F[X] => S.coeff k) h
  exact ⟨by simpa [quartic,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hc 0,
    by simpa [quartic,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hc 1,
    by simpa [quartic,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hc 2,
    by simpa [quartic,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hc 3,
    by simpa [quartic,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hc 4⟩

/-- The only possible kernel direction of the five polynomial coefficients
has Plücker quadratic value minus one on a primitive generator. -/
theorem seed_separates (x y : Fin 4 → F)
    (h : top x*bottom y-bottom x*top y=0) : ∀ i j, wedge x y i j=0 := by
  let w := wedge x y
  have expand : top x*bottom y-bottom x*top y =
      quartic (-w 1 3) (-w 0 1) (-w 0 1+w 0 3+w 2 3)
        (w 0 2+w 0 3-w 1 3) (w 0 2-w 1 2) := by
    simp only [top,bottom,quartic,w,wedge,map_neg,map_sub,map_mul,map_add]
    ring
  rw [expand] at h
  obtain ⟨e0,e1,e2,e3,e4⟩ := quartic_zero h
  have quad : w 0 1*w 2 3-w 0 2*w 1 3+w 0 3*w 1 2=0 := by simp only [w,wedge]; ring
  have a : w 0 1=0 := neg_eq_zero.mp e1
  have b : w 1 3=0 := neg_eq_zero.mp e0
  have v : w 0 3^2=0 := by
    linear_combination -quad + (w 2 3)*a - (w 0 2)*b + (w 0 3)*e3 - (w 0 3)*e4 + (w 0 3)*b
  have c : w 0 3=0 := by simpa using v
  have d : w 2 3=0 := by linear_combination e2+a-c
  have e : w 0 2=0 := by linear_combination e3-c+b
  have f : w 1 2=0 := by linear_combination e-e4
  intro i j
  have flip (i j : Fin 4) : wedge x y j i = -wedge x y i j := by unfold wedge; ring
  change w i j=0
  fin_cases i <;> fin_cases j <;> first
    | assumption
    | exact sub_self _
    | exact (flip _ _).trans (neg_eq_zero.mpr (by assumption))

private theorem product_test {P Q a b c d : F[X]} (nz : P≠0 ∨ Q≠0)
    (hx : P*a+Q*b=0) (hy : P*c+Q*d=0) : a*d-b*c=0 := by
  rcases nz with hp|hq
  · exact (mul_eq_zero.mp (show P*(a*d-b*c)=0 by linear_combination d*hx-b*hy)).resolve_left hp
  · exact (mul_eq_zero.mp (show Q*(a*d-b*c)=0 by linear_combination a*hy-c*hx)).resolve_left hq

def column {b : ℕ} (M : Matrix (Fin b) (Fin 4) F) (j : Fin 4) : F[X] :=
  ∑ i : Fin b, C (M i j)*X^i.val

def Encodes {b : ℕ} (M : Matrix (Fin b) (Fin 4) F) (P Q : F[X]) : Prop :=
  column M 0=(X+X^2)*P ∧ column M 1= -X^2*P-Q ∧
  column M 2=X^2*Q ∧ column M 3= -P+X*Q

private theorem kernel_row {b : ℕ} {M : Matrix (Fin b) (Fin 4) F} {P Q : F[X]}
    (h : Encodes M P Q) (x : Fin 4 → F) (hx : M.mulVec x=0) :
    P*top x+Q*bottom x=0 := by
  have z : ∑ j : Fin 4, C (x j)*column M j=0 := by
    simp only [column,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have row : ∑ j : Fin 4, M i j*x j=0 := congrFun hx i
    calc
      _ = (∑ j : Fin 4, C (M i j*x j)) * X^i.val := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; rw [map_mul]; ring
      _ = 0 := by rw [← map_sum, row, map_zero, zero_mul]
  rw [Fin.sum_univ_four, h.1, h.2.1, h.2.2.1, h.2.2.2] at z
  simp only [top,bottom]
  linear_combination z

/-- Any nonzero polynomial input gives column rank at least three for its
coefficient matrix. All fields, sizes and characteristics share this seed. -/
theorem encoded_rank {b : ℕ} {M : Matrix (Fin b) (Fin 4) F} {P Q : F[X]}
    (h : Encodes M P Q) (nz : P≠0 ∨ Q≠0) : 3 ≤ M.rank := by
  classical
  let K := LinearMap.ker M.mulVecLin
  have small : Module.finrank F K ≤ 1 := by
    by_cases bot : K=⊥
    · rw [bot,finrank_bot]; decide
    obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by simpa [funext_iff] using hx0
    let ev := (LinearMap.proj j : (Fin 4 → F) →ₗ[F] F).comp K.subtype
    have inj : Function.Injective ev := by
      apply (LinearMap.ker_eq_bot).mp
      apply LinearMap.ker_eq_bot'.mpr
      intro y hy
      apply Subtype.ext
      funext i
      have z := seed_separates x (y : Fin 4 → F)
        (product_test nz (kernel_row h x hx) (kernel_row h _ y.property)) j i
      change (y : Fin 4 → F) j=0 at hy
      simpa [wedge,hy,hj] using z
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  have dim := M.mulVecLin.finrank_range_add_finrank_ker
  change Module.finrank F (LinearMap.ker M.mulVecLin) ≤ 1 at small
  change 3 ≤ Module.finrank F (LinearMap.range M.mulVecLin)
  simp only [Module.finrank_fin_fun] at dim
  omega

private def pack {n : ℕ} (v : Fin n → F) : F[X] := ∑ i : Fin n, C (v i)*X^i.val

private theorem pack_coeff {n : ℕ} (v : Fin n → F) (k : ℕ) :
    (pack v).coeff k = if h : k<n then v ⟨k,h⟩ else 0 := by
  classical
  simp only [pack,finset_sum_coeff,coeff_C_mul_X_pow]
  by_cases h : k<n
  · rw [dif_pos h,Finset.sum_eq_single (⟨k,h⟩ : Fin n)]
    · simp
    · intro j _ ne
      have nev : k ≠ j.val := fun e => ne (Fin.ext e.symm)
      simp [nev,Ne.symm nev]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have nev : j.val ≠ k := by have := j.isLt; omega
    simp [nev,Ne.symm nev]

def outputs (P Q : F[X]) : Fin 4 → F[X] :=
  ![(X+X^2)*P, -X^2*P-Q, X^2*Q, -P+X*Q]

private def qParam {n : ℕ} (M : Matrix (Fin (n+2)) (Fin 4) F) (i : Fin n) : F :=
  M ⟨i.val+2,by omega⟩ 2

private def pParam {n : ℕ} (M : Matrix (Fin (n+2)) (Fin 4) F) (i : Fin n) : F :=
  (X * pack (qParam M)).coeff i.val - M ⟨i.val,by omega⟩ 3

def predicted {n : ℕ} (M : Matrix (Fin (n+2)) (Fin 4) F) (i : Fin (n+2)) (j : Fin 4) : F :=
  (outputs (pack (pParam M)) (pack (qParam M)) j).coeff i.val

/-- The first two columns, the first two cells of column three and the last
two cells of column four are the measurements. Other cells recover P and Q. -/
abbrev Sensor (n : ℕ) := (Fin (n+2) × Fin 2) ⊕ (Fin 2 ⊕ Fin 2)

def position {n : ℕ} : Sensor n → Fin (n+2) × Fin 4
  | .inl (i,j) => (i,⟨j.val,by omega⟩)
  | .inr (.inl i) => (⟨i.val,by omega⟩,2)
  | .inr (.inr i) => (⟨n+i.val,by omega⟩,3)

def reading {n : ℕ} (M : Matrix (Fin (n+2)) (Fin 4) F) (s : Sensor n) : F :=
  M (position s).1 (position s).2 - predicted M (position s).1 (position s).2

theorem sensor_count (n : ℕ) : Fintype.card (Sensor n) = 2*(n+2)+4 := by
  simp [Sensor,Nat.mul_comm]

private theorem matches_prediction {n : ℕ} (M : Matrix (Fin (n+2)) (Fin 4) F)
    (h : ∀ s, reading M s=0) (i : Fin (n+2)) (j : Fin 4) : M i j=predicted M i j := by
  have obs (s : Sensor n) := sub_eq_zero.mp (h s)
  fin_cases j
  · exact obs (.inl (i,0))
  · exact obs (.inl (i,1))
  · by_cases low : i.val<2
    · exact obs (.inr (.inl ⟨i.val,low⟩))
    · let k : Fin n := ⟨i.val-2, by have := i.isLt; omega⟩
      have eq : i.val=k.val+2 := by dsimp [k]; omega
      change M i 2 = (X^2*pack (qParam M)).coeff i.val
      rw [eq,coeff_X_pow_mul,pack_coeff,dif_pos k.isLt]
      exact congrArg (fun l => M l 2) (Fin.ext eq)
  · by_cases low : i.val<n
    · change M i 3 = (-pack (pParam M)+X*pack (qParam M)).coeff i.val
      rw [coeff_add,coeff_neg,pack_coeff,dif_pos low]
      simp [pParam]
    · let k : Fin 2 := ⟨i.val-n,by have := i.isLt; omega⟩
      have eq : i=⟨n+k.val,by have := k.isLt; omega⟩ := Fin.ext (by dsimp [k]; omega)
      exact eq ▸ obs (.inr (.inr k))

private theorem output_tail {n : ℕ} (u v : Fin n → F) (k : ℕ) (hk : n+2 ≤ k) (j : Fin 4) :
    (outputs (pack u) (pack v) j).coeff k=0 := by
  have shift (z : Fin n → F) (d : ℕ) (hd : d≤2) : (X^d*pack z).coeff k=0 := by
    simp [coeff_X_pow_mul', show d≤k by omega, pack_coeff, Nat.not_lt.mpr (show n≤k-d by omega)]
  have first (z : Fin n → F) : (X*pack z).coeff k=0 := by simpa using shift z 1 (by decide)
  have base (z : Fin n → F) : (pack z).coeff k=0 := by simpa using shift z 0 (by decide)
  fin_cases j <;> simp [outputs,add_mul,neg_mul,first,base,shift _ 2 (by decide)]

/-- For every width b=n+2, these 2b+4 fixed signed-integer coefficient
readings detect every nonzero rank-at-most-two matrix over every field. -/
theorem rectangle_detects {n : ℕ} (M : Matrix (Fin (n+2)) (Fin 4) F) (hr : M.rank ≤ 2)
    (h : ∀ s, reading M s=0) : M=0 := by
  have cols (j : Fin 4) : column M j = outputs (pack (pParam M)) (pack (qParam M)) j := by
    ext k
    change (pack (fun i => M i j)).coeff k=_
    rw [pack_coeff]
    split_ifs with lo
    · exact matches_prediction M h ⟨k,lo⟩ j
    · exact (output_tail _ _ k (by omega) j).symm
  have enc : Encodes M (pack (pParam M)) (pack (qParam M)) :=
    ⟨cols 0,cols 1,cols 2,cols 3⟩
  have zero : pack (pParam M)=0 ∧ pack (qParam M)=0 := by
    by_contra nz
    have large := encoded_rank enc (not_and_or.mp nz)
    omega
  ext i j
  have z := matches_prediction M h i j
  simp only [predicted,zero.1,zero.2] at z
  fin_cases j <;> simpa [outputs] using z

end

end SpectralCertificates.PolynomialProbes
