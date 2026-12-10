import CrossRows

/-!
A pivot may observe arbitrary off-block linear combinations. Its blind
subspace is the actual joint kernel of these forms. Residual constraints
keep rows that need not be obtainable from individual pivot products.
-/

namespace Joint

variable {I B J : Type}

structure GeneralRows (g : I → B) (J : Type) where
  active : I → J → Prop
  neighbor : I → J → Vec I → Bool
  tail : I → J → Vec I → Bool
  linear : ∀ i j, active i j → ∀ x y, neighbor i j (add x y) =
    (neighbor i j x ^^ neighbor i j y)
  outside : ∀ i j, active i j → ∀ v, block g (g i) v → neighbor i j v = false
  affine : ∀ i j, active i j → ∀ x y z, tail i j (add (add x y) z) =
    ((tail i j x ^^ tail i j y) ^^ tail i j z)
  residual : Vec I → Prop
  residual_flat : ∀ P, Flat P → ∀ a, Sub (dir P) (block g a) → Flat (meet P residual)

variable {g : I → B} (R : GeneralRows g J)

def valid (x : Vec I) : Prop :=
  R.residual x ∧ ∀ i j, R.active i j → (x i && R.neighbor i j x) = R.tail i j x

def branch (P : Vec I → Prop) (i : I) (b : Bool) (x : Vec I) : Prop :=
  P x ∧ x i = b ∧ ∀ j, R.active i j → (b && R.neighbor i j x) = R.tail i j x

def blind (i : I) (v : Vec I) : Prop :=
  ∀ j, R.active i j → R.neighbor i j v = false

theorem block_blind (i : I) : Sub (block g (g i)) (blind R i) :=
  fun v hv j h => R.outside i j h v hv

theorem blind_space (i : I) : Space (blind R i) := by
  refine ⟨block_blind R i _ (space_block g (g i)).1,?_⟩
  intro x y hx hy j h
  rw [R.linear i j h, hx j h, hy j h]
  rfl

theorem branch_exact (P : Vec I → Prop) (i : I) (b : Bool) (x : Vec I) :
    meet (branch R P i b) (valid R) x ↔ meet P (valid R) x ∧ x i = b := by
  constructor
  · rintro ⟨⟨hx,hi,_⟩,h⟩
    exact ⟨⟨hx,h⟩, hi⟩
  · rintro ⟨⟨hx,h⟩,hi⟩
    refine ⟨⟨hx,hi,?_⟩,h⟩
    intro j hj
    rw [←hi]
    exact h.2 i j hj

theorem branch_sub (P : Vec I → Prop) (i : I) (b : Bool) :
    Sub (branch R P i b) P :=
  fun _ h => h.1

variable {P : Vec I → Prop}

theorem branch_flat (flat : Flat P) (i : I) (b : Bool) : Flat (branch R P i b) := by
  intro x y z hx hy hz
  refine ⟨flat x y z hx.1 hy.1 hz.1, ?_, ?_⟩
  · simp only [add,hx.2.1,hy.2.1,hz.2.1,Bool.xor_self,Bool.false_xor]
  · intro j hj
    rw [R.affine i j hj, ←hx.2.2 j hj, ←hy.2.2 j hj, ←hz.2.2 j hj]
    simp only [R.linear i j hj, Bool.and_xor_distrib_left]

theorem branch_dir_sub_kill (flat : Flat P) (i : I) (b : Bool)
    (ne : ∃ x, branch R P i b x) :
    Sub (dir (branch R P i b)) (kill (dir P) i) := by
  obtain ⟨x,hx⟩ := ne
  intro v hv
  have hvx := hv x hx
  constructor
  · have diff := diff_dir flat hx.1 hvx.1
    rw [←add_assoc, add_self, zero_add] at diff
    exact diff
  · have e := hvx.2.1.trans hx.2.1.symm
    exact Bool.xor_right_inj.mp (e.trans (Bool.xor_false (x i)).symm)

theorem branch_common (P : Vec I → Prop) (i : I)
    (ne0 : ∃ x, branch R P i false x) (ne1 : ∃ x, branch R P i true x) :
    Sub (meet (dir (branch R P i false)) (dir (branch R P i true))) (blind R i) := by
  obtain ⟨x,hx⟩ := ne0
  obtain ⟨y,hy⟩ := ne1
  intro v hv j h
  have e := R.affine i j h (add x v) x y
  have eq : add (add (add x v) x) y = add y v := by
    rw [add_comm x v, add_assoc v x x, add_self, add_zero, add_comm v y]
  rw [eq, ←(hv.2 y hy).2.2 j h, ←(hv.1 x hx).2.2 j h, ←hx.2.2 j h, ←hy.2.2 j h] at e
  simp only [R.linear i j h, Bool.true_and, Bool.false_and, Bool.false_xor] at e
  exact Bool.xor_right_inj.mp (e.trans (Bool.xor_false _).symm)

theorem branch_leaf_flat (flat : Flat P) (a : B) (small : Sub (dir P) (block g a)) :
    Flat (meet P (valid R)) := by
  intro x y z hx hy hz
  have t := R.residual_flat P flat a small x y z
    ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩ ⟨hz.1,hz.2.1⟩
  refine ⟨t.1,t.2,?_⟩
  intro i j h
  rw [R.affine i j h, ←hx.2.2 i j h, ←hy.2.2 i j h, ←hz.2.2 i j h]
  rw [R.linear i j h, R.linear i j h]
  by_cases hi : g i = a
  · have eq (u : Vec I) (hu : P u) : R.neighbor i j u = R.neighbor i j x := by
      have s := small _ (diff_dir flat hu hx.1)
      rw [←hi] at s
      have e := R.outside i j h _ s
      rw [R.linear i j h] at e
      exact Bool.xor_left_inj.mp (e.trans (Bool.xor_self _).symm)
    simp only [add, eq y hy.1, eq z hz.1,
      Bool.xor_self,Bool.false_xor,Bool.and_xor_distrib_right]
  · have eq (u : Vec I) (hu : P u) : u i = x i := by
      have e := small _ (diff_dir flat hu hx.1) i hi
      exact Bool.xor_left_inj.mp (e.trans (Bool.xor_self (x i)).symm)
    simp only [add, eq y hy.1, eq z hz.1,
      Bool.xor_self,Bool.false_xor,Bool.and_xor_distrib_left]

def fullRows (Q : Rows g) : GeneralRows g I where
  active i j := g i ≠ g j
  neighbor _ j x := x j
  tail := Q.L
  linear _ _ _ _ _ := rfl
  outside _ j h _ hv := hv j (Ne.symm h)
  affine i j _ := Q.affine i j
  residual _ := True
  residual_flat _ hp _ _ x y z hx hy hz := ⟨hp x y z hx.1 hy.1 hz.1, trivial⟩

theorem full_valid (Q : Rows g) : valid (fullRows Q) = good Q := by
  funext x
  exact propext ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩

theorem full_blind (Q : Rows g) (i : I) : blind (fullRows Q) i = block g (g i) := by
  funext x
  exact propext ⟨fun h j hj => h j (Ne.symm hj),fun h j hj => h j (Ne.symm hj)⟩

end Joint
