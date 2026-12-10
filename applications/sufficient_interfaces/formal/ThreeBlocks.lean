import CrossRows
import AffineCount

/-!
Exact symbolic witness counts for complete multipartite zero products.
No evaluation of an exponentially long truth table occurs in this proof.
-/
namespace Joint

abbrev Grid (B : Type) (t : Nat) := B × Fin t

def gridRows (B : Type) (t : Nat) : Rows (fun i : Grid B t => i.1) where
  L _ _ _ := false
  affine _ _ _ _ _ := rfl

def zeroRows (t : Nat) := gridRows (Fin 3) t

theorem all_bits (t : Nat) : HasCount (fun _ : Vec (Fin t) => True) (2^t) := by
  induction t with
  | zero =>
    refine ⟨[zero (Fin 0)],by simp,?_,rfl⟩
    intro x
    exact ⟨fun _ => trivial, fun _ => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | succ t ih =>
    have count (b : Bool) : HasCount (fun x : Vec (Fin (t+1)) => x 0 = b) (2^t) := by
      let prepend : Vec (Fin t) → Vec (Fin (t+1)) :=
        fun x i => Fin.cases (motive := fun _ => Bool) b x i
      apply hasCount_transport ih prepend
      · intro x y _ _ h
        funext i
        exact congrFun h i.succ
      · intro x
        constructor
        · intro x0
          refine ⟨fun i => x i.succ,trivial,?_⟩
          funext i
          cases i using Fin.cases with
          | zero => exact x0.symm
          | succ i => rfl
        · rintro ⟨y,_,rfl⟩
          rfl
    rw [Nat.pow_succ,Nat.mul_two]
    apply hasCount_join (count false) (count true)
    · intro x h k
      exact Bool.false_ne_true (h.symm.trans k)
    · intro x
      exact ⟨fun _ => by cases e : x 0 <;> simp [e],fun _ => trivial⟩

private theorem one_block {B : Type} (a : B) (t : Nat) :
    HasCount (block (fun i : Grid B t => i.1) a) (2^t) := by
  classical
  let fill : Vec (Fin t) → Vec (Grid B t) :=
    fun y j => if j.1 = a then y j.2 else false
  apply hasCount_transport (all_bits t) fill
  · intro x y _ _ h
    funext i
    simpa [fill] using congrFun h (a,i)
  · intro x
    constructor
    · intro h
      refine ⟨fun i => x (a,i),trivial,?_⟩
      funext j
      obtain ⟨b,i⟩ := j
      by_cases e : b = a
      · subst b
        simp [fill]
      · simp [fill,e,h (b,i) e]
    · rintro ⟨y,_,rfl⟩
      intro i hi
      exact if_neg hi

private theorem nonzero_bits {I : Type} {A : Vec I → Prop} {n : Nat}
    (h : HasCount A n) (p : A (zero I)) :
    HasCount (fun x => x ≠ zero I ∧ A x) (n-1) := by
  classical
  obtain ⟨xs,dx,hx,rfl⟩ := h
  refine ⟨xs.erase (zero I),dx.erase _,?_,List.length_erase_of_mem ((hx _).mpr p)⟩
  intro x
  rw [dx.mem_erase_iff,hx]

private def activeBlocks {B : Type} (t : Nat) (bs : List B) (x : Vec (Grid B t)) :=
  x ≠ zero (Grid B t) ∧ ∃ a, a ∈ bs ∧ block Prod.fst a x

private theorem active_count {B : Type} (t : Nat) (bs : List B) (distinct : bs.Nodup) :
    HasCount (activeBlocks t bs) (bs.length * (2^t-1)) := by
  induction bs with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    apply hasCount_empty
    rintro ⟨x,_,a,h,_⟩
    contradiction
  | cons a bs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have ca := nonzero_bits (one_block a t) (space_block Prod.fst a).1
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply hasCount_join ca (ih nd)
    · rintro x ⟨ne,h⟩ ⟨_,b,hb,k⟩
      apply ne
      funext j
      by_cases e : j.1 = a
      · exact k j (fun ee => fresh ((ee.symm.trans e) ▸ hb))
      · exact h j e
    · intro x
      constructor
      · rintro ⟨ne,b,hb,k⟩
        rcases List.mem_cons.mp hb with rfl | h
        · exact Or.inl ⟨ne,k⟩
        · exact Or.inr ⟨ne,b,h,k⟩
      · rintro (⟨ne,h⟩ | ⟨ne,b,hb,k⟩)
        · exact ⟨ne,a,by simp,h⟩
        · exact ⟨ne,b,List.mem_cons_of_mem _ hb,k⟩

/-- The sum counts each nonzero vector in its unique active block,
with the common zero recovered exactly once. -/
theorem grid_count {B : Type} (t : Nat) (bs : List B) (distinct : bs.Nodup)
    (cover : ∀ b, b ∈ bs) :
    HasCount (good (gridRows B t)) (1 + bs.length * (2^t-1)) := by
  have single : HasCount (fun x => x = zero (Grid B t)) 1 :=
    ⟨[zero (Grid B t)],by simp,fun _ => List.mem_singleton,rfl⟩
  apply hasCount_join single (active_count t bs distinct)
  · exact fun _ h k => k.1 h
  · intro x
    constructor
    · intro ok
      by_cases n : x = zero _
      · exact Or.inl n
      have live : ∃ i, x i = true := by
        apply Classical.byContradiction
        intro bad
        apply n
        funext i
        cases e : x i with
        | false => rfl
        | true => exact False.elim (bad ⟨i,e⟩)
      obtain ⟨i,h⟩ := live
      refine Or.inr ⟨n,i.1,cover i.1,?_⟩
      intro j diff
      exact Bool.and_eq_false_imp.mp (ok i j (Ne.symm diff)) h
    · rintro (rfl | ⟨_,a,_,h⟩)
      · exact fun _ _ _ => rfl
      intro i j diff
      by_cases e : i.1 = a
      · have hj : j.1 ≠ a := fun f => diff (e.trans f.symm)
        rw [h j hj,Bool.and_false]
        rfl
      · rw [h i e,Bool.false_and]
        rfl

theorem three_blocks (t : Nat) :
    HasCount (good (zeroRows t)) (1 + 3 * (2^t-1)) := by
  exact grid_count t ([0,1,2] : List (Fin 3)) (by decide) (by decide)

theorem count_766 : HasCount (good (zeroRows 8)) 766 := three_blocks 8


/-! The same quadratic coordinates permit a different count after
changing a constant on one unordered pair, in both orientations. -/

variable {B : Type} {t : Nat}

def pairRows [DecidableEq B] (p q : Grid B t) :
    Rows (fun i : Grid B t => i.1) where
  L i j _ := decide ((i = p ∧ j = q) ∨ (i = q ∧ j = p))
  affine i j _ _ _ := by simp

def pairWitness [DecidableEq B] (p q : Grid B t) : Vec (Grid B t) :=
  fun i => decide (i = p ∨ i = q)

theorem pair_unique [DecidableEq B] (p q : Grid B t) (diff : p.1 ≠ q.1)
    (x : Vec (Grid B t)) :
    good (pairRows p q) x ↔ x = pairWitness p q := by
  constructor
  · intro h
    have forced : (x p && x q) = true := by
      simpa [pairRows] using h p q diff
    obtain ⟨hp,hq⟩ := (Bool.and_eq_true _ _).mp forced
    funext i
    by_cases ip : i = p
    · subst i
      simp [pairWitness,hp]
    by_cases iq : i = q
    · subst i
      simp [pairWitness,hq]
    have ei : x i = false := by
      by_cases eq : i.1 = p.1
      · have ij : q.1 ≠ i.1 := fun e => diff (eq.symm.trans e.symm)
        simpa [pairRows,ip,iq,hq] using h q i ij
      · simpa [pairRows,ip,iq,hp] using h p i (Ne.symm eq)
    simp [pairWitness,ip,iq,ei]
  · rintro rfl i j ij
    have ne : i ≠ j := fun e => ij (congrArg Prod.fst e)
    simp only [pairWitness,pairRows]
    by_cases ip : i = p
    · subst i
      have neq : j ≠ p := Ne.symm ne
      simp [neq]
    by_cases iq : i = q
    · subst i
      have neq : j ≠ q := Ne.symm ne
      simp [neq]
    simp [ip,iq]

theorem pair_count [DecidableEq B] (p q : Grid B t) (diff : p.1 ≠ q.1) :
    HasCount (good (pairRows p q)) 1 := by
  refine ⟨[pairWitness p q],by simp,?_,rfl⟩
  intro x
  rw [List.mem_singleton, pair_unique p q diff]

def rowBit (R : Rows (fun i : Grid B t => i.1)) (i j : Grid B t)
    (x : Vec (Grid B t)) : Bool := (x i && x j) ^^ R.L i j x

def rowPolar (R : Rows (fun i : Grid B t => i.1)) (i j : Grid B t)
    (x y : Vec (Grid B t)) : Bool :=
  rowBit R i j (add x y) ^^ rowBit R i j x ^^ rowBit R i j y ^^ rowBit R i j (zero _)

private theorem polar_cancel (a b c d e : Bool) :
    ((a ^^ e) ^^ (b ^^ e) ^^ (c ^^ e) ^^ (d ^^ e)) =
    ((a ^^ false) ^^ (b ^^ false) ^^ (c ^^ false) ^^ (d ^^ false)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem pair_polar [DecidableEq B] (p q : Grid B t) :
    rowPolar (pairRows p q) = rowPolar (gridRows B t) := by
  funext i j x y
  exact polar_cancel (add x y i && add x y j) (x i && x j) (y i && y j)
    (zero _ i && zero _ j) ((pairRows p q).L i j x)

theorem same_polar_different_counts :
    ∃ R : Rows (fun i : Grid (Fin 3) 8 => i.1),
    rowPolar R = rowPolar (zeroRows 8) ∧
    HasCount (good R) 1 ∧ HasCount (good (zeroRows 8)) 766 := by
  let p : Grid (Fin 3) 8 := (0,0)
  let q : Grid (Fin 3) 8 := (1,0)
  exact ⟨pairRows p q,pair_polar p q,pair_count p q (by decide),count_766⟩

theorem off_count {t : Nat} (a : Fin 3) :
    HasCount (fun x : Vec (Grid (Fin 3) t) => x ≠ zero _ ∧ block Prod.fst a x) (2^t-1) :=
  nonzero_bits (one_block a t) (space_block Prod.fst a).1

theorem grid_covers (t : Nat) : ∃ is : List (Grid (Fin 3) t), Covers is := by
  refine ⟨([0,1,2] : List (Fin 3)).flatMap (fun a => List.ofFn fun j : Fin t => (a,j)),?_⟩
  rintro ⟨b,k⟩
  have all : ∀ a : Fin 3, a ∈ ([0,1,2] : List (Fin 3)) := by decide
  exact List.mem_flatMap.mpr ⟨b,all b,List.mem_ofFn.mpr ⟨k,rfl⟩⟩

end Joint
