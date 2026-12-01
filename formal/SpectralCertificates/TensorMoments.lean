import SpectralCertificates.PermutationAverage
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace SpectralCertificates.TensorMoments

open Matrix Submodule
open scoped Matrix Pointwise

variable {d m : ℕ} {α : Type*}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℚ
abbrev TensorMat (d m : ℕ) := Matrix (Fin m → Fin d) (Fin m → Fin d) ℚ

/-- The Kronecker product in the tuple-indexed product basis. -/
def tensorMatrix (A : Fin m → Mat d) : TensorMat d m := fun I J => ∏ j, A j (I j) (J j)

def tensorPower (m : ℕ) (A : Mat d) : TensorMat d m := tensorMatrix (fun _ => A)

def tensorVector (m : ℕ) (v : Fin d → ℚ) : (Fin m → Fin d) → ℚ := fun I => ∏ i, v (I i)

private theorem tensor_one : tensorMatrix (fun _ : Fin m => (1 : Mat d)) = 1 := by
  classical
  ext I J
  simp only [tensorMatrix,Matrix.one_apply,Fintype.prod_boole,funext_iff]
  by_cases h : ∀ i, I i = J i <;> simp [h]

private theorem tensor_mul (A B : Fin m → Mat d) :
    tensorMatrix (fun i => A i * B i) = tensorMatrix A * tensorMatrix B := by
  classical
  ext I J
  simp only [tensorMatrix,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

private theorem power_word (T : α → Mat d) (m : ℕ) (w : List α) :
    (w.map (fun i => tensorPower m (T i))).prod = tensorPower m (w.map T).prod := by
  induction w with
  | nil => simpa [tensorPower] using (tensor_one (d := d) (m := m)).symm
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [ih]
    exact (tensor_mul _ _).symm

/-- Raising the output of each actual word to its m-th power is exactly the row/column
observation of the word in the m-fold lifted system, also for m = 0. -/
theorem tensor_word_moment (T : α → Mat d) (c b : Fin d → ℚ) (w : List α) (m : ℕ) :
    tensorVector m c ⬝ᵥ ((w.map (fun i => tensorPower m (T i))).prod *ᵥ tensorVector m b) =
      (c ⬝ᵥ ((w.map T).prod *ᵥ b))^m := by
  classical
  rw [power_word]
  have act (A : Mat d) :
      tensorPower m A *ᵥ tensorVector m b = tensorVector m (A *ᵥ b) := by
    funext I
    simp only [Matrix.mulVec,dotProduct,tensorPower,tensorMatrix,tensorVector,
      Fintype.prod_sum,Finset.prod_mul_distrib]
  rw [act]
  simp only [dotProduct,tensorVector,Fintype.sum_pow,Finset.prod_mul_distrib]

private def slotMonomials (B : α → Mat d) (m k : ℕ) : Set (TensorMat d m) :=
  {X | ∃ v : Fin m → List α, k ≤ ∑ i, (v i).length ∧ tensorMatrix (fun i => ((v i).map B).prod) = X}

private def slotLayer (B : α → Mat d) (m k : ℕ) : Submodule ℚ (TensorMat d m) :=
  Submodule.span ℚ (slotMonomials B m k)

private theorem layer_mul (B : α → Mat d) (m u v : ℕ) :
    slotLayer B m u * slotLayer B m v ≤ slotLayer B m (u+v) := by
  rw [slotLayer,slotLayer,Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨w,hw,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  apply Submodule.subset_span
  refine ⟨fun i => w i ++ z i,?_,?_⟩
  · simpa only [List.length_append,Finset.sum_add_distrib] using add_le_add hw hz
  · simp only [List.map_append,List.prod_append,tensor_mul]

private def maskTerm (a : ℚ) (B : Mat d) (mask : Fin m → Bool) : TensorMat d m :=
  (∏ h, if mask h then (1 : ℚ) else a) • tensorMatrix (fun h => if mask h then B else 1)

private theorem expand_letter (m : ℕ) (a : ℚ) (B : Mat d) :
    tensorPower m (a • 1+B) = ∑ mask : Fin m → Bool, maskTerm a B mask := by
  classical
  ext I J
  let term (h : Fin m) (v : Bool) := if v then B (I h) (J h) else a * (1 : Mat d) (I h) (J h)
  have each (h : Fin m) : (a • (1 : Mat d)+B) (I h) (J h) = ∑ v : Bool, term h v := by
    simp [term,Fintype.sum_bool,Matrix.add_apply,Matrix.smul_apply,add_comm]
  change (∏ h, (a • (1 : Mat d)+B) (I h) (J h)) = _
  simp_rw [each]
  rw [Fintype.prod_sum]
  simp only [Matrix.sum_apply,maskTerm,Matrix.smul_apply,smul_eq_mul,tensorMatrix]
  apply Finset.sum_congr rfl
  intro mask _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro h _
  cases hv : mask h <;> simp [term,hv]

private theorem deviation_layer (a : α → ℚ) (B : α → Mat d) (m : ℕ) (j : α) :
    tensorPower m (a j • 1+B j) - (a j)^m • 1 ∈ slotLayer B m 1 := by
  classical
  let emptyMask : Fin m → Bool := fun _ => false
  have term0 : maskTerm (a j) (B j) emptyMask = (a j)^m • 1 := by
    simp [maskTerm,emptyMask,tensor_one]
  rw [expand_letter,← Finset.sum_erase_add _ _ (Finset.mem_univ emptyMask),term0,add_sub_cancel_right]
  apply Submodule.sum_mem
  intro mask hm
  obtain ⟨ne,_⟩ := Finset.mem_erase.mp hm
  have hit : ∃ i, mask i = true := by
    by_contra! h
    exact ne (funext fun i => Bool.eq_false_of_not_eq_true (h i))
  obtain ⟨i,hi⟩ := hit
  apply Submodule.smul_mem
  apply Submodule.subset_span
  let w (h : Fin m) : List α := if mask h then [j] else []
  refine ⟨w,?_,?_⟩
  · have le := Finset.single_le_sum (f := fun h => (w h).length)
      (fun h _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa [w,hi] using le
  · apply congrArg (tensorMatrix (m := m) (d := d))
    funext h
    cases hh : mask h <;> simp [w,hh]

private theorem long_slot_zero (B : α → Mat d) (m D k : ℕ)
    (nil : ∀ w : List α, w.length = D+1 → (w.map B).prod = 0) (large : m*D < k) :
    slotLayer B m k = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro X ⟨w,hw,rfl⟩
  have over : ∃ i, D < (w i).length := by
    by_contra! within
    have sumle := Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin m => D)
      (fun i _ => within i)
    have count : ∑ i, (w i).length ≤ m*D := by simpa [nsmul_eq_mul] using sumle
    exact (Nat.not_lt_of_ge (hw.trans count)) large
  obtain ⟨i,over⟩ := over
  have kill : ((w i).map B).prod = 0 := by
    rw [← List.take_append_drop (D+1) (w i),List.map_append,List.prod_append]
    rw [nil _ (by simp [Nat.min_eq_left (by omega : D+1 ≤ (w i).length)]),zero_mul]
  change tensorMatrix (fun i => ((w i).map B).prod) = 0
  ext I J
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [kill])

/-- The deviation of each actual tensor letter from its scalar part belongs to a family
whose products vanish past mD. Every monomial in a word of lifted deviations selects a
nonempty mask of slots at each letter; a length above mD forces an original slot past D. -/
theorem tensor_deviation_nilpotence (a : α → ℚ) (B : α → Mat d) (D m : ℕ)
    (nil : ∀ w : List α, w.length = D+1 → (w.map B).prod = 0)
    (w : List α) (len : m*D < w.length) :
    (w.map (fun i => tensorPower m (a i • 1+B i) - (a i)^m • 1)).prod = 0 := by
  let E (i : α) := tensorPower m (a i • 1+B i) - (a i)^m • 1
  have graded (v : List α) : (v.map E).prod ∈ slotLayer B m v.length := by
    induction v with
    | nil =>
      apply Submodule.subset_span
      exact ⟨fun _ => [],by simp,by simpa using (tensor_one (m := m) (d := d))⟩
    | cons i v ih =>
      have prod := layer_mul B m 1 v.length (Submodule.mul_mem_mul (deviation_layer a B m i) ih)
      simpa [E,Nat.add_comm] using prod
  have zero := graded w
  rw [long_slot_zero B m D w.length nil len] at zero
  exact zero

end SpectralCertificates.TensorMoments

namespace SpectralCertificates.TensorMoments

open Matrix PermutationAverage
open scoped Matrix

private def output {q : Type*} [Fintype q] (c b : q → ℚ) : Matrix q q ℚ →ₗ[ℚ] ℚ where
  toFun X := c ⬝ᵥ (X *ᵥ b)
  map_add' X Y := by simp only [Matrix.add_mulVec,dotProduct_add]
  map_smul' r X := by simp only [Matrix.smul_mulVec_assoc,dotProduct_smul,RingHom.id_apply]

/-- The m-th moment of the actual ordered observations is a readout of a commutative
coefficient table truncated at mD. Taking the lifted deviations themselves as generators
requires no independence assumption or change of observable. -/
theorem permutation_moment_chart {n d : ℕ} (a : Fin n → ℚ) (B : Fin n → Mat d)
    (c b : Fin d → ℚ) (D m : ℕ) (nil : ∀ w : List (Fin n), w.length = D+1 → (w.map B).prod = 0) :
    let T := fun i => a i • (1 : Mat d) + B i
    let E := fun i => tensorPower m (T i) - (a i)^m • (1 : TensorMat d m)
    let coord := fun (i j : Fin n) => if j = i then (1:ℚ) else 0
    let P := coefficientChart (fun i => (a i)^m) coord
    (n.factorial : ℚ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), (c ⬝ᵥ (ordered T σ *ᵥ b))^m =
      tensorVector m c ⬝ᵥ ((∑ q ∈ P.support.filter (fun q => q.toMultiset.card ≤ m*D),
        P.coeff q • symProduct E q.toMultiset) *ᵥ tensorVector m b) := by
  classical
  let T := fun i => a i • (1 : Mat d) + B i
  let E := fun i => tensorPower m (T i) - (a i)^m • (1 : TensorMat d m)
  let coord := fun (i j : Fin n) => if j = i then (1:ℚ) else 0
  let F := output (tensorVector m c) (tensorVector m b)
  have bound (w : List (Fin n)) (h : w.length = m*D+1) : (w.map E).prod = 0 :=
    tensor_deviation_nilpotence a B D m nil w (by omega)
  have expansion (i : Fin n) : (a i)^m • (1 : TensorMat d m)+∑ j, coord i j • E j = tensorPower m (T i) := by
    simp only [coord,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true,E]
    abel
  have form := nilpotent_permutation_chart (fun i => (a i)^m) coord E (m*D) bound
  simp only [expansion] at form
  have obs (σ : Equiv.Perm (Fin n)) :
      F (ordered (fun i => tensorPower m (T i)) σ) = (c ⬝ᵥ (ordered T σ *ᵥ b))^m := by
    simpa [F,output,ordered,List.map_ofFn,Function.comp_def] using
      tensor_word_moment T c b (List.ofFn (fun i => σ i)) m
  change _ = F _
  rw [← form,average,map_smul,map_sum]
  simp only [obs,smul_eq_mul,T]

end SpectralCertificates.TensorMoments
