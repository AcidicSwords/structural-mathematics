import ThreeBlocks

/-!
A single affine leaf cannot collect many points from different nonzero
blocks. A second occupied block forces the leaf to be exactly a pair.
-/

namespace Joint

variable {t : Nat}

theorem support_one {x : Vec (Grid (Fin 3) t)} (h : good (zeroRows t) x)
    (i : Grid (Fin 3) t) (hi : x i = true) :
    block Prod.fst i.1 x := by
  intro j hji
  have e : (x i && x j) = false := h i j (Ne.symm hji)
  simpa only [hi,Bool.true_and] using e

theorem unique_block {x : Vec (Grid (Fin 3) t)} (h : good (zeroRows t) x)
    (nz : x ≠ zero _) :
    ∃ a, block Prod.fst a x ∧ ∀ b, block Prod.fst b x → b = a := by
  have ex : ∃ i, x i = true := by
    apply Classical.byContradiction
    intro bad
    apply nz
    funext i
    cases hi : x i
    · rfl
    · exact False.elim (bad ⟨i,hi⟩)
  obtain ⟨i,hi⟩ := ex
  refine ⟨i.1,support_one h i hi,?_⟩
  intro b hb
  apply Classical.byContradiction
  intro e
  exact Bool.noConfusion (hi.symm.trans (hb i (Ne.symm e)))

theorem off_block_witness {V : Vec (Grid (Fin 3) t) → Prop}
    (h : ¬ ∃ a : Fin 3, Sub V (block Prod.fst a)) (a : Fin 3) :
    ∃ x, V x ∧ ∃ i, i.1 ≠ a ∧ x i = true := by
  apply Classical.byContradiction
  intro bad
  refine h ⟨a,?_⟩
  intro x hx i hi
  cases e : x i
  · rfl
  · exact False.elim (bad ⟨x,hx,i,hi,e⟩)

theorem same_block_from_four {x y z : Vec (Grid (Fin 3) t)} {i j : Grid (Fin 3) t}
    (diff : i.1 ≠ j.1)
    (hx : block Prod.fst i.1 x) (hy : block Prod.fst j.1 y)
    (hz : block Prod.fst i.1 z)
    (ht : block Prod.fst j.1 (add (add x y) z)) :
    z = x := by
  funext k
  by_cases e : k.1 = i.1
  · have neq : k.1 ≠ j.1 := fun H => diff (e.symm.trans H)
    have t₀ := ht k neq
    simp only [add, hy k neq, Bool.xor_false] at t₀
    exact Bool.xor_right_inj.mp (t₀.trans (Bool.xor_self (x k)).symm)
  · exact (hz k e).trans (hx k e).symm

theorem leaf_shape {V : Vec (Grid (Fin 3) t) → Prop} (f : Flat V)
    (s : Sub V (good (zeroRows t))) :
    (∃ a : Fin 3, Sub V (block Prod.fst a)) ∨
      ∃ x y, x ≠ y ∧ x ≠ zero _ ∧ y ≠ zero _ ∧ (∀ z, V z ↔ z=x ∨ z=y) := by
  by_cases h : ∃ a : Fin 3, Sub V (block Prod.fst a)
  · exact Or.inl h
  obtain ⟨x,hx,i,_,xi⟩ := off_block_witness h 0
  obtain ⟨y,hy,j,diff,yj⟩ := off_block_witness h i.1
  have bx := support_one (s x hx) i xi
  have by' := support_one (s y hy) j yj
  have xj := bx j diff
  have yi := by' i (Ne.symm diff)
  refine Or.inr ⟨x,y,?_,?_,?_,?_⟩
  · intro e
    exact Bool.noConfusion (xi.symm.trans ((congrFun e i).trans yi))
  · intro e
    exact Bool.noConfusion (xi.symm.trans (congrFun e i))
  · intro e
    exact Bool.noConfusion (yj.symm.trans (congrFun e j))
  intro z
  constructor
  · intro hz
    have t₀ := s _ (f _ _ _ hx hy hz)
    cases zi : z i with
    | true =>
      have bz := support_one (s z hz) i zi
      have tj : add (add x y) z j = true := by simp [add,xj,yj,bz j diff]
      exact Or.inl (same_block_from_four (Ne.symm diff) bx by' bz (support_one t₀ j tj))
    | false =>
      have ti : add (add x y) z i = true := by simp [add,xi,yi,zi]
      have bt := support_one t₀ i ti
      have zj : z j = true := by
        have eq := bt j diff
        simpa [add,xj,yj] using eq
      have bz := support_one (s z hz) j zj
      rw [add_comm x y] at bt
      exact Or.inr (same_block_from_four diff by' bx bz bt)
  · rintro (rfl | rfl)
    · exact hx
    · exact hy

end Joint
