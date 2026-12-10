import Std

namespace Joint

abbrev Vec (I : Type) := I → Bool
variable {I B : Type}
def add (x y : Vec I) : Vec I := fun i => x i ^^ y i
def zero (I : Type) : Vec I := fun _ => false
def Space (S : Vec I → Prop) : Prop :=
  S (zero I) ∧ ∀ x y, S x → S y → S (add x y)
def Sub (A B : Vec I → Prop) : Prop := ∀ x, A x → B x
def meet (A B : Vec I → Prop) : Vec I → Prop := fun x => A x ∧ B x
def kill (S : Vec I → Prop) (i : I) : Vec I → Prop := fun x => S x ∧ x i = false
def Covers (is : List I) := ∀ i, i ∈ is
def Flat (P : Vec I → Prop) :=
  ∀ x y z, P x → P y → P z → P (add (add x y) z)
def dir (P : Vec I → Prop) : Vec I → Prop := fun v => ∀ x, P x → P (add x v)
def block (g : I → B) (a : B) : Vec I → Prop := fun x => ∀ i, g i ≠ a → x i = false

theorem add_zero (x : Vec I) : add x (zero I) = x := by
  funext i
  simp [add, zero]

theorem zero_add (x : Vec I) : add (zero I) x = x := by
  funext i
  simp [add, zero]

theorem add_self (x : Vec I) : add x x = zero I := by
  funext i
  simp [add, zero]

theorem add_comm (x y : Vec I) : add x y = add y x := by
  funext i
  unfold add
  cases x i <;> cases y i <;> rfl

theorem add_assoc (x y z : Vec I) : add (add x y) z = add x (add y z) := by
  funext i
  unfold add
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem dir_space (P : Vec I → Prop) : Space (dir P) := by
  constructor
  · intro x h
    rwa [add_zero]
  · intro u v hu hv x hx
    rw [← add_assoc]
    exact hv _ (hu _ hx)

theorem diff_dir {P : Vec I → Prop} (hp : Flat P) {x y : Vec I} (hx : P x) (hy : P y) :
    dir P (add x y) := by
  intro z hz
  rw [← add_assoc]
  exact hp _ _ _ hz hx hy

theorem space_meet {S T : Vec I → Prop} (s : Space S) (t : Space T) : Space (meet S T) :=
  ⟨⟨s.1,t.1⟩, fun x y hx hy => ⟨s.2 x y hx.1 hy.1,t.2 x y hx.2 hy.2⟩⟩

theorem space_kill {S : Vec I → Prop} (s : Space S) (i : I) : Space (kill S i) := by
  refine ⟨⟨s.1,rfl⟩,fun x y hx hy => ⟨s.2 x y hx.1 hy.1,?_⟩⟩
  simp only [add,hx.2,hy.2]
  rfl

theorem space_block (g : I → B) (a : B) : Space (block g a) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro x y hx hy i hi
  simp [add, hx i hi, hy i hi]

end Joint
