import SpectralCertificates.ContextualInteraction
import Mathlib.Data.Nat.Digits
import Mathlib.GroupTheory.Perm.Fin

/-! RR.08: square-zero contextual swap interactions and factorially many integer outputs. -/

namespace SpectralCertificates.DigitInteractions

open ContextualInteraction Matrix
open scoped Matrix Pointwise

variable {n : ℕ} {J : Type*}

def digit (i : Fin n) : ℕ := i.val + 1

private def triangular (a x d : ℤ) : Mat 2 := !![a,x;0,d]

def letter (B : ℕ) (i : Fin n) : Mat 2 := triangular B (digit i) 1

def left (p : Fin n × Fin n) := [p.1,p.2]
def right (p : Fin n × Fin n) := [p.2,p.1]

private theorem tri_mul (a x d b y e : ℤ) :
    triangular a x d * triangular b y e = triangular (a*b) (a*y+x*e) (d*e) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangular,Matrix.mul_apply,Fin.sum_univ_two]

private theorem tri_sub (a x y d : ℤ) : triangular a x d - triangular a y d = triangular 0 (x-y) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangular]

private theorem tri_zero : triangular 0 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The empty word and all chronological products have the exact little-endian upper-right entry. -/
theorem word_product (B : ℕ) (w : List (Fin n)) :
    (w.map (letter B)).prod = !![(B:ℤ)^w.length,((Nat.ofDigits B (w.map digit) : ℕ) : ℤ);0,1] := by
  change _ = triangular _ _ _
  induction w with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triangular,Matrix.one_apply,Nat.ofDigits]
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons,letter,ih,tri_mul,List.length_cons,Nat.ofDigits,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_id,one_mul,mul_one]
    rw [pow_succ',add_comm]

/-- The selected scalar is the actual integer row/column observation of the ordinary source word. -/
def output (B : ℕ) (w : List (Fin n)) : ℤ :=
  observation (letter B) left right ![1,0] ![0,1] (w.map Sum.inl)

private theorem read_off (A : Mat 2) : ((![1,0] : Fin 2 → ℤ) ᵥ* A) ⬝ᵥ ![0,1] = A 0 1 := by
  simp [Matrix.vecMul, dotProduct,Fin.sum_univ_two]

theorem output_digits (B : ℕ) (w : List (Fin n)) :
    output B w = ((Nat.ofDigits B (w.map digit) : ℕ) : ℤ) := by
  rw [output,observation,read_off]
  change ((w.map Sum.inl).map (Sum.elim (letter B) (defect (letter B) left right))).prod 0 1 = _
  simp only [List.map_map,Function.comp_def,Sum.elim_inl,word_product]
  rfl

theorem output_power_sum (B : ℕ) (w : List (Fin n)) :
    output B w = (((w.map digit).mapIdx fun j a => a * B^j).sum : ℤ) := by
  rw [output_digits,Nat.ofDigits_eq_sum_mapIdx]

/-- Positivity of every represented digit gives injectivity even across different word lengths. -/
theorem output_injective (B : ℕ) (hB : n < B) : Function.Injective (output (n:=n) B) := by
  classical
  intro w z hwz
  by_cases h : n = 0
  · subst n
    exact Subsingleton.elim _ _
  have hb : 1 < B := by omega
  have recover (t : List (Fin n)) : Nat.digits B (Nat.ofDigits B (t.map digit)) = t.map digit := by
    apply Nat.digits_ofDigits B hb
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact lt_of_le_of_lt (by exact i.isLt) hB
    · intro hn
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp (List.getLast_mem hn)
      rw [← eq]
      simp [digit]
  have eq : Nat.ofDigits B (w.map digit) = Nat.ofDigits B (z.map digit) := by
    simpa only [output_digits,Int.natCast_inj] using hwz
  have digitsEq := congrArg (Nat.digits B) eq
  rw [recover,recover] at digitsEq
  apply (List.map_injective_iff (f:=digit)).mpr ?_ digitsEq
  intro a b hab
  apply Fin.ext
  exact Nat.add_right_cancel hab

/-- All n! permutations have pairwise distinct actual source outputs, including n = 0 or 1. -/
theorem permutation_outputs (B : ℕ) (hB : n < B) :
    (Finset.univ.image (fun σ : Equiv.Perm (Fin n) => output B (List.ofFn σ))).card = n.factorial := by
  rw [Finset.card_image_of_injective,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  intro σ τ h
  exact Equiv.ext (congrFun (List.ofFn_injective (output_injective B hB h)))

/-- Any explicit list containing the output of every permutation has length at least n!. -/
theorem output_listing_lower_bound (B : ℕ) (hB : n < B) (xs : List ℤ)
    (cover : ∀ σ : Equiv.Perm (Fin n), output B (List.ofFn σ) ∈ xs) : n.factorial ≤ xs.length := by
  rw [← permutation_outputs B hB]
  refine le_trans (Finset.card_le_card (t:=xs.toFinset) ?_) ?_
  · rintro _ h
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp h
    exact List.mem_toFinset.mpr (cover σ)
  · exact List.toFinset_card_le _

private theorem defect_form (B : ℕ) (l r : J → List (Fin n)) (lengths : ∀ j, (l j).length = (r j).length) (j : J) :
    ∃ x, defect (letter B) l r j = triangular 0 x 0 := by
  refine ⟨((Nat.ofDigits B ((l j).map digit) : ℕ) : ℤ) - ((Nat.ofDigits B ((r j).map digit) : ℕ) : ℤ),?_⟩
  rw [defect,word_product,word_product,lengths]
  apply tri_sub

private theorem marked_form (B : ℕ) (l r : J → List (Fin n)) (lengths : ∀ j, (l j).length = (r j).length)
    (w : List (Fin n ⊕ J)) : ∃ a x d : ℤ, markedValue (letter B) l r w = triangular a x d ∧
      (0 < Returns.marks w → a=0 ∧ d=0) ∧ (1 < Returns.marks w → x=0) := by
  induction w with
  | nil =>
    refine ⟨1,0,1,?_,by simp [Returns.marks],by simp [Returns.marks]⟩
    simpa [markedValue,Returns.wordValue] using (word_product (n:=n) B [])
  | cons h w ih =>
    obtain ⟨a,x,d,prior,one,two⟩ := ih
    cases h with
    | inl i =>
      refine ⟨B*a,B*x+digit i*d,d,?_,?_,?_⟩
      · change letter B i * markedValue (letter B) l r w = _
        rw [prior,letter,tri_mul,one_mul]
      · intro hm
        obtain ⟨ha,hd⟩ := one hm
        simp [ha,hd]
      · intro hm
        change 1 < Returns.marks w at hm
        simp [(one (by omega)).2,two hm]
    | inr j =>
      obtain ⟨z,hz⟩ := defect_form B l r lengths j
      refine ⟨0,z*d,0,?_,by simp,?_⟩
      · change defect (letter B) l r j * markedValue (letter B) l r w = _
        rw [hz,prior,tri_mul]; simp
      · intro hm
        change 1 < Returns.marks w + 1 at hm
        simp [(one (by omega)).2]

/-- Equal-length relations include all adjacent swaps. Two marked occurrences anywhere in
the word annihilate the full product, and the square of their contextual ideal is zero. -/
theorem equal_length_square_zero (B : ℕ) (l r : J → List (Fin n)) (lengths : ∀ j, (l j).length = (r j).length) :
    (∀ w, 2 ≤ Returns.marks w → markedValue (letter B) l r w = 0) ∧
      contextualIdeal (letter B) l r ^ 2 = ⊥ := by
  have vanish (w : List (Fin n ⊕ J)) (ht : 2 ≤ Returns.marks w) : markedValue (letter B) l r w = 0 := by
    obtain ⟨a,x,d,eq,one,two⟩ := marked_form B l r lengths w
    obtain ⟨rfl,rfl⟩ := one (by omega)
    simpa [two (by omega),tri_zero] using eq
  refine ⟨vanish,?_⟩
  rw [← (contextual_powers (letter B) l r 1).1]
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  change markedValue (letter B) l r w = 0
  exact vanish w (by omega)

/-- A single adjacent-swap observation is the exact signed difference of the digits times B−1. -/
theorem swap_observation (B : ℕ) (i j : Fin n) :
    observation (letter B) left right ![1,0] ![0,1] [Sum.inr (i,j)] =
      ((B:ℤ)-1)*((j.val:ℤ)-i.val) := by
  rw [observation,read_off]
  simp [markedValue,Returns.wordValue,defect,left,right,letter,tri_mul,triangular,digit]
  ring

/-- A first-order swap is detectable exactly when the alphabet has two or more letters. -/
theorem detectable_swap_iff (B : ℕ) (hB : n < B) :
    (∃ w : List (Fin n ⊕ (Fin n × Fin n)), Returns.marks w = 1 ∧
      observation (letter B) left right ![1,0] ![0,1] w ≠ 0) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨w,count,h⟩
    by_contra small
    have equal (p : Fin n × Fin n) : left p = right p := by
      have e : p.1 = p.2 := by apply Fin.ext; have := p.1.isLt; have := p.2.isLt; omega
      simp [left,right,e]
    obtain ⟨u,p,t,rfl,ht⟩ := Returns.first_mark_split w 0 count
    apply h
    simp [observation,markedValue,Returns.wordValue,List.prod_append,defect,equal]
  · intro two
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    refine ⟨[Sum.inr (i,j)],rfl,?_⟩
    rw [swap_observation]
    have hb : (1:ℤ) < B := by exact_mod_cast (show 1<B by omega)
    simp [i,j]; omega

/-- For the very same labelled source, every two-mark product vanishes while the permutation
observations attain exactly n! different integers. -/
theorem swap_degree_and_cardinality (B : ℕ) (hB : n < B) :
    (∀ w : List (Fin n ⊕ (Fin n × Fin n)), 2 ≤ Returns.marks w →
      markedValue (letter B) left right w = 0) ∧
      contextualIdeal (letter (n:=n) B) left right ^ 2 = ⊥ ∧
      (Finset.univ.image (fun σ : Equiv.Perm (Fin n) => output B (List.ofFn σ))).card = n.factorial := by
  obtain ⟨vanish,ideal⟩ := equal_length_square_zero (n:=n) B left right (fun _ => rfl)
  exact ⟨vanish,ideal,permutation_outputs B hB⟩

end SpectralCertificates.DigitInteractions
