import Space

/-!
Complete cross-block equations on a supplied Boolean frame. A cross row has
the form x_i x_j = L_ij(x). Its tail may involve every coordinate. Both
orientations may be supplied by copying the same tail, or may enforce
distinct constraints (whose difference is affine). The initial affine
side conditions are represented by a separate flat predicate.
-/

namespace Joint

variable {I B : Type}

/-- Every right side preserves ternary XOR, the affine operation on a Boolean space. -/
structure Rows (g : I → B) where
  L : I → I → Vec I → Bool
  affine : ∀ i j x y z, L i j (add (add x y) z) = ((L i j x ^^ L i j y) ^^ L i j z)

variable {g : I → B} (R : Rows g)

def good (x : Vec I) : Prop :=
  ∀ i j, g i ≠ g j → (x i && x j) = R.L i j x

/-- Fix one bit and use every outgoing cross row at that bit.
All original equations still have to be tested on the resulting slice. -/
def child (P : Vec I → Prop) (i : I) (b : Bool) (x : Vec I) : Prop :=
  P x ∧ x i = b ∧ ∀ j, g i ≠ g j → (b && x j) = R.L i j x

theorem exact_split (P : Vec I → Prop) (i : I) (b : Bool) (x : Vec I) :
    meet (child R P i b) (good R) x ↔ meet P (good R) x ∧ x i = b := by
  constructor
  · rintro ⟨⟨hx,hi,_⟩,h⟩
    exact ⟨⟨hx,h⟩, hi⟩
  · rintro ⟨⟨hx,h⟩,hi⟩
    refine ⟨⟨hx,hi,?_⟩,h⟩
    intro j hj
    rw [←hi]
    exact h i j hj

theorem child_sub (P : Vec I → Prop) (i : I) (b : Bool) :
    Sub (child R P i b) P :=
  fun _ h => h.1

variable {P : Vec I → Prop}

theorem child_flat (flat : Flat P) (i : I) (b : Bool) : Flat (child R P i b) := by
  intro x y z hx hy hz
  refine ⟨flat x y z hx.1 hy.1 hz.1, ?_, ?_⟩
  · simp only [add,hx.2.1,hy.2.1,hz.2.1,Bool.xor_self,Bool.false_xor]
  · intro j hj
    rw [R.affine, ←hx.2.2 j hj, ←hy.2.2 j hj, ←hz.2.2 j hj]
    simp only [add, Bool.and_xor_distrib_left]

theorem child_dir_sub_kill (flat : Flat P) (i : I) (b : Bool)
    (ne : ∃ x, child R P i b x) :
    Sub (dir (child R P i b)) (kill (dir P) i) := by
  obtain ⟨x,hx⟩ := ne
  intro v hv
  have hvx := hv x hx
  constructor
  · have diff := diff_dir flat hx.1 hvx.1
    rw [←add_assoc, add_self, zero_add] at diff
    exact diff
  · have e := hvx.2.1.trans hx.2.1.symm
    exact Bool.xor_right_inj.mp (e.trans (Bool.xor_false (x i)).symm)

/-- The affine tails cancel between directions in the two children, even
when the two base points are different. The common direction can vary
only inside the selected coordinate's block. -/
theorem common_dir (P : Vec I → Prop) (i : I)
    (ne0 : ∃ x, child R P i false x) (ne1 : ∃ x, child R P i true x) :
    Sub (meet (dir (child R P i false)) (dir (child R P i true))) (block g (g i)) := by
  obtain ⟨x,hx⟩ := ne0
  obtain ⟨y,hy⟩ := ne1
  intro v hv j hj
  have h := Ne.symm hj
  have e := R.affine i j (add x v) x y
  have eq : add (add (add x v) x) y = add y v := by
    rw [add_comm x v, add_assoc v x x, add_self, add_zero, add_comm v y]
  rw [eq, ←(hv.2 y hy).2.2 j h, ←(hv.1 x hx).2.2 j h, ←hx.2.2 j h, ←hy.2.2 j h] at e
  simp only [Bool.true_and, Bool.false_and, Bool.false_xor] at e
  exact Bool.xor_right_inj.mp (e.trans (Bool.xor_false (y j)).symm)

/-- A cross product has a constant factor on any flat varying in a single
block. Its restriction is affine, so the entire solution slice is flat. -/
theorem leaf_flat (flat : Flat P) (a : B) (small : Sub (dir P) (block g a)) :
    Flat (meet P (good R)) := by
  intro x y z hx hy hz
  refine ⟨flat x y z hx.1 hy.1 hz.1,?_⟩
  intro i j h
  have constBit (l : I) (hl : g l ≠ a) (t : Vec I) (ht : P t) : t l = x l := by
    have diff := diff_dir flat ht hx.1
    have e := small _ diff l hl
    exact Bool.xor_left_inj.mp (e.trans (Bool.xor_self (x l)).symm)
  rw [R.affine, ←hx.2 i j h, ←hy.2 i j h, ←hz.2 i j h]
  by_cases hi : g i = a
  · have hj : g j ≠ a := fun he => h (hi.trans he.symm)
    simp only [add, constBit j hj y hy.1, constBit j hj z hz.1,
      Bool.xor_self,Bool.false_xor,Bool.and_xor_distrib_right]
  · simp only [add, constBit i hi y hy.1, constBit i hi z hz.1,
      Bool.xor_self,Bool.false_xor,Bool.and_xor_distrib_left]

end Joint
