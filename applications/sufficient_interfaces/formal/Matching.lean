import SI17
import ThreeBlocks
import TallyTests

/-!
Two blocks with a perfect matching deleted. Each pivot has one extra
blind coordinate. This exhausts the free allowance in the defect bound.
Right sides and additional flat constraints are arbitrary.
-/
namespace Joint

variable {n : Nat}

def missingMate (i : Grid Bool n) : Grid Bool n := (!i.1, i.2)

def matchingRows (R : Rows (fun i : Grid Bool n => i.1)) :
    GeneralRows (fun i : Grid Bool n => i.1) (Grid Bool n) where
  active i j := i.1 ≠ j.1 ∧ i.2 ≠ j.2
  neighbor _ j x := x j
  tail := R.L
  linear _ _ _ _ _ := rfl
  outside _ j h _ hv := hv j (Ne.symm h.1)
  affine i j _ := R.affine i j
  residual _ := True
  residual_flat _ hp _ _ x y z hx hy hz := ⟨hp x y z hx.1 hy.1 hz.1, trivial⟩

variable (R : Rows (fun i : Grid Bool n => i.1))

theorem matching_kernel (i : Grid Bool n) :
    kill (blind (matchingRows R) i) (missingMate i) = block Prod.fst i.1 := by
  funext v
  apply propext
  constructor
  · rintro ⟨hv,hm⟩ j hj
    by_cases h : i.2 = j.2
    · have e : j = missingMate i := by
        apply Prod.ext
        case snd => exact h.symm
        change j.1 = !i.1
        revert hj
        cases j.1 <;> cases i.1 <;> decide
      rw [e]
      exact hm
    · exact hv j ⟨Ne.symm hj,h⟩
  · intro hv
    refine ⟨block_blind (matchingRows R) i _ hv, hv _ ?_⟩
    change (!i.1) ≠ i.1
    cases i.1 <;> decide

theorem matching_dimension {is : List (Grid Bool n)} (cov : Covers is)
    (i : Grid Bool n) :
    dim is (blind (matchingRows R) i) = dim is (block Prod.fst i.1) + 1 := by
  have live : ∃ v, blind (matchingRows R) i v ∧ v (missingMate i) = true := by
    refine ⟨unitBit (missingMate i), ?_, by simp [unitBit]⟩
    intro j hj
    have h : j ≠ missingMate i := fun e => hj.2 (congrArg Prod.snd e).symm
    change unitBit (missingMate i) j = false
    simp [unitBit,h]
  have cov' : Covers (missingMate i :: is) := fun j => List.mem_cons_of_mem _ (cov j)
  rw [dim_canonical cov cov' (blind_space _ _),dim,if_pos live,matching_kernel,Nat.add_comm]

theorem matching_defect {is : List (Grid Bool n)} (cov : Covers is) :
    DefectAtMost is (matchingRows R) 0 := by
  intro i
  rw [matching_dimension R cov i, Nat.add_zero]
  exact Nat.le_refl _

def matchingList (n : Nat) : List (Grid Bool n) :=
  (List.ofFn fun j : Fin n => (false,j)) ++ (List.ofFn fun j : Fin n => (true,j))

theorem matching_covers (n : Nat) : Covers (matchingList n) := by
  rintro ⟨b,j⟩
  cases b
  · exact List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))

theorem matching_count {P : Vec (Grid Bool n) → Prop} (flat : Flat P) :
    ∃ t k m, Run (matchingList n) (matchingRows R) 0 P t ∧
      k ≤ (2*n)^3 + 1 ∧
      Tally (matchingList n) (meet P (valid (matchingRows R))) k m ∧
      HasCount (meet P (valid (matchingRows R))) m ∧
      (0 < m ↔ ∃ x, P x ∧ valid (matchingRows R) x) := by
  have cov := matching_covers n
  obtain ⟨t,k,m,run,b,_,c,z,ans,_,pos,_⟩ :=
    structured_count (matchingRows R) cov (matching_defect R cov) flat
  have hc := cost_le (matchingList n) (fun i => i.1) 0 P
  have len : (matchingList n).length = 2*n := by simp [matchingList, Nat.two_mul]
  rw [len] at hc
  simp only [Nat.mul_zero,Nat.pow_zero,Nat.mul_one] at c
  exact ⟨t,k,m,run,by omega,z,ans,pos⟩


private theorem ofFn_distinct {A : Type} (f : Fin n → A)
    (inj : ∀ i j, f i = f j → i = j) : (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨i,h⟩ := List.mem_ofFn.mp h
      exact Fin.succ_ne_zero i (inj _ _ h)
    · exact ih _ (fun i j h => Fin.succ_inj.mp (inj _ _ h))

def matchedPair (j : Fin n) : Vec (Grid Bool n) := fun i => decide (i.2 = j)

theorem matched_pairs_count (n : Nat) :
    HasCount (fun x : Vec (Grid Bool n) => ∃ j, matchedPair j = x) n := by
  refine ⟨List.ofFn matchedPair,ofFn_distinct _ ?_,fun _ => List.mem_ofFn,List.length_ofFn⟩
  intro i j eq
  simpa [matchedPair] using congrFun eq (false,i)

/-- With zero tails the new solutions have both endpoints of exactly
one deleted edge switched on. Each deleted edge contributes one. -/
theorem matching_zero_count (n : Nat) :
    HasCount (valid (matchingRows (gridRows Bool n))) (1 + 2 * (2^n - 1) + n) := by
  have single := grid_count n [false,true] (by decide) (by decide)
  apply hasCount_join single (matched_pairs_count n)
  · rintro x ok ⟨j,rfl⟩
    have h := ok (false,j) (true,j) (by simp)
    simp [matchedPair,gridRows] at h
  intro x
  constructor
  · intro ok
    by_cases h : ∃ k : Fin n, x (false,k) = true ∧ x (true,k) = true
    · obtain ⟨k,a,b⟩ := h
      refine Or.inr ⟨k,?_⟩
      funext i
      obtain ⟨c,j⟩ := i
      by_cases e : j = k
      · subst j
        cases c <;> simp [matchedPair,a,b]
      · have q := ok.2 (c,j) (!c,k) ⟨by cases c <;> simp,e⟩
        have g : x (!c,k) = true := by cases c <;> assumption
        change (x (c,j) && x (!c,k)) = false at q
        simp [g] at q
        simp [matchedPair,e,q]
    · left
      rintro ⟨a,j⟩ ⟨b,k⟩ ab
      by_cases e : j = k
      · subst j
        change (x (a,k) && x (b,k)) = false
        apply Bool.eq_false_iff.mpr
        rw [Ne,Bool.and_eq_true]
        rintro ⟨ha,hb⟩
        apply h
        refine ⟨k,?_⟩
        change a ≠ b at ab
        cases a <;> cases b <;> first | contradiction | exact ⟨ha,hb⟩ | exact ⟨hb,ha⟩
      · exact ok.2 _ _ ⟨ab,e⟩
  · rintro (ok | ⟨k,rfl⟩)
    · exact ⟨trivial,fun i j e => ok i j e.1⟩
    · refine ⟨trivial,?_⟩
      intro i j hij
      change (matchedPair k i && matchedPair k j) = false
      apply Bool.eq_false_iff.mpr
      rw [Ne,Bool.and_eq_true]
      rintro ⟨a,b⟩
      exact hij.2 ((of_decide_eq_true a).trans (of_decide_eq_true b).symm)

theorem count_8203 : HasCount (valid (matchingRows (gridRows Bool 12))) 8203 :=
  matching_zero_count 12

end Joint
