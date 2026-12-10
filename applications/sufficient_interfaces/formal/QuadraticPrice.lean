import LargeSpace
import QuadTranslate
namespace Joint.Exec
variable {I J : Type} {f : Vec I → Vec J} {S : Vec I → Prop} {is : List I}

def Isotropic (f : Vec I → Vec J) (S : Vec I → Prop) :=
  ∀ x y, S x → S y → f (add x y) = add (add (f x) (f y)) (f (zero I))

theorem isotropic_iff (sp : Space S) : Isotropic f S ↔ AffineOn f S := by
  constructor
  · intro h x y z hx hy hz
    rw [h _ _ (sp.2 x y hx hy) hz,h x y hx hy]
    funext i
    simp only [add,Bool.xor_assoc]
    rw [Bool.xor_left_comm (f (zero I) i) (f z i),Bool.xor_self,Bool.xor_false]
  · intro h x y hx hy
    simpa only [add_zero] using h x y (zero I) hx hy sp.1

theorem translated_budget (ci : Covers is) (n k : Nat) (sp : Space S)
    (budget : is.length ≤ dim is S + n)
    (pieces : ∀ v, AffineRegions f (fun x => S (add v x)) k) :
    ∃ a, a ≤ 2^n*k ∧ AffineRegions f (fun _ => True) a := by
  induction n generalizing k S with
  | zero =>
    have total (x : Vec I) : S x := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨_,e,_⟩ := enlarge ci sp bad
      have := dim_le is (fun y => S y ∨ S (add x y))
      omega
    have eq : (fun x => S (add (zero I) x)) = (fun _ => True) :=
      funext fun _ => propext ⟨fun _ => trivial, fun _ => total _⟩
    exact ⟨k,by simp,eq ▸ pieces (zero I)⟩
  | succ n ih =>
    by_cases h : ∀ x, S x
    · have eq : (fun x => S (add (zero I) x)) = (fun _ => True) :=
        funext fun _ => propext ⟨fun _ => trivial, fun _ => h _⟩
      exact ⟨k,Nat.le_mul_of_pos_left k (Nat.two_pow_pos _),eq ▸ pieces (zero I)⟩
    obtain ⟨v,bad⟩ := Classical.not_forall.mp h
    obtain ⟨s,d,dis⟩ := enlarge ci sp bad
    have p (u : Vec I) :
        AffineRegions f (fun x => S (add u x) ∨ S (add v (add u x))) (k+k) := by
      refine .join (pieces u) (pieces (add v u)) ?_ ?_
      · intro x a b
        rw [add_assoc] at b
        exact dis _ a b
      · intro x
        rw [add_assoc]
    obtain ⟨a,b,l⟩ := ih (k+k) s (by omega) p
    refine ⟨a,?_,l⟩
    rw [Nat.pow_succ,Nat.mul_assoc, Nat.two_mul]
    exact b

theorem quadratic_optimum (ci : Covers is) (nd : is.Nodup)
    (q : ∀ j, QuadBit (fun x => f x j)) (s : Space S) (iso : Isotropic f S)
    (best : ∀ T, Space T → Isotropic f T → dim is T ≤ dim is S) :
    let m := 2^(is.length - dim is S)
    Cover (FunctionGraph f) m ∧ (∀ k, Cover (FunctionGraph f) k → m ≤ k) ∧
    ∀ pieces : List (Vec (Sum I J) → Prop), (∀ A ∈ pieces, Flat A) →
      (∀ z, FunctionGraph f z ↔ ∃ A ∈ pieces, A z) → m ≤ pieces.length := by
  have upper (P : Vec I → Prop) (hp : Flat P) (ne : ∃ x, P x) (a : AffineOn f P) :
      dim is (dir P) ≤ dim is S :=
    best _ (dir_space _) ((isotropic_iff (dir_space P)).mpr (dir_affine q hp ne a))
  have finish {k : Nat} (h : 2^is.length ≤ k * 2^(dim is S)) :
      2^(is.length-dim is S) ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (dim is S))
    rw [←Nat.pow_add,Nat.sub_add_cancel (dim_le _ _)]
    exact h
  have lower (k : Nat) (c : Cover (FunctionGraph f) k) := finish (graph_cost ci nd upper c)
  refine ⟨?_,lower,fun l fl ex => finish (graph_cost_overlap ci nd upper l fl ex)⟩
  have hp : Flat S := fun x y z hx hy hz => s.2 _ _ (s.2 _ _ hx hy) hz
  have base (v : Vec I) : AffineRegions f (fun x => S (add v x)) 1 := by
    obtain ⟨a,b⟩ := translate_flat_affine q hp ((isotropic_iff s).mp iso) v
    exact .leaf a b
  obtain ⟨a,b,ar⟩ := translated_budget ci (is.length-dim is S) 1 s (by omega) base
  have cover := graph_cover_iff.mpr ar
  rw [Nat.mul_one] at b
  exact Nat.le_antisymm b (lower a cover) ▸ cover

theorem best_isotropic (is : List I) (f : Vec I → Vec J) :
    ∃ S, Space S ∧ Isotropic f S ∧ ∀ T, Space T → Isotropic f T → dim is T ≤ dim is S := by
  let A := {S : Vec I → Prop // Space S ∧ Isotropic f S}
  have z : Isotropic f (fun x => x = zero I) := by
    rintro _ _ rfl rfl
    rw [add_self,add_self,zero_add]
  let a : A := ⟨(fun x => x = zero I),⟨rfl,by rintro _ _ rfl rfl; exact add_self _⟩,z⟩
  letI : Nonempty A := ⟨a⟩
  obtain ⟨s,h⟩ := attain (fun b : A => is.length - dim is b.val)
  refine ⟨s.val,s.property.1,s.property.2,?_⟩
  intro T sp iso
  have v : is.length - dim is s.val ≤ is.length - dim is T := h ⟨T,sp,iso⟩
  have := dim_le is T
  omega

end Joint.Exec
