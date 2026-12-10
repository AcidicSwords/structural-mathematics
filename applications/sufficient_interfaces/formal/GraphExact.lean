import GraphCost
import FreeCount
namespace Joint.Exec
variable {I : Type} {is : List I}
abbrev Wire (I : Type) := Sum (I × Bool) I
def ab (z : Vec (Wire I)) : Vec I := fun i => z (.inl (i,false))
def insertAnd (y : Vec (Sum I I)) : Vec (Wire I)
  | .inl (i,false) => y (.inl i)
  | .inl (i,true) => y (.inr i)
  | .inr i => y (.inl i) && y (.inr i)

theorem entire_cube (cov : Covers is) (nd : is.Nodup) :
    HasCount (fun _ : Vec I => True) (2^is.length) := by
  classical
  have eq : Free is = (fun _ => True) := by
    funext x
    exact propext ⟨fun _ => trivial, fun _ j h => (h (cov j)).elim⟩
  rw [←eq]
  exact free_count nd

theorem graph_exact_count (cov : Covers is) (nd : is.Nodup) :
    HasCount (GraphAnd (I:=I)) (2^is.length * 2^is.length) := by
  have one := entire_cube cov nd
  apply hasCount_transport (hasCount_product one one) insertAnd
  · intro x y _ _ h
    funext j
    cases j with
    | inl i => exact congrFun h (.inl (i,false))
    | inr i => exact congrFun h (.inl (i,true))
  · intro y
    constructor
    · intro hy
      refine ⟨zipBits (ab y) (fun i => y (.inl (i,true))),⟨trivial,trivial⟩,?_⟩
      funext j
      cases j with
      | inl p => obtain ⟨i,b⟩ := p; cases b <;> rfl
      | inr i => exact (hy i).symm
    · rintro ⟨x,_,rfl⟩
      intro i
      rfl

theorem graph_layer (a : Vec I) : Flat (fun z => GraphAnd z ∧ ab z = a) := by
  intro x y z hx hy hz
  have eq (i : I) (u : Vec (Wire I)) (e : ab u = a) : u (.inl (i,false)) = a i :=
    congrFun e i
  constructor
  · intro i
    simp only [add,hx.1 i,hy.1 i,hz.1 i,eq i x hx.2,eq i y hy.2,eq i z hz.2,
      Bool.xor_self,Bool.false_xor,Bool.and_xor_distrib_left]
  · funext i
    change ((x (.inl (i,false)) ^^ y (.inl (i,false))) ^^ z (.inl (i,false))) = a i
    rw [eq i x hx.2,eq i y hy.2,eq i z hz.2,Bool.xor_self,Bool.false_xor]

theorem graph_layers (l : List (Vec I)) (nd : l.Nodup) (ne : l ≠ []) :
    Cover (fun z => GraphAnd z ∧ ab z ∈ l) l.length := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l = []
    · subst l
      simp only [List.mem_singleton,List.length_singleton]
      exact .leaf (graph_layer a)
    obtain ⟨out,d⟩ := List.nodup_cons.mp nd
    rw [List.length_cons]
    apply Cover.join (ih d e) (.leaf (graph_layer a))
    · intro z h g
      exact out (g.2 ▸ h.2)
    · intro z
      simp only [List.mem_cons,and_or_left]
      exact or_comm

theorem graph_upper (cov : Covers is) (nd : is.Nodup) :
    Cover (GraphAnd (I:=I)) (2^is.length) := by
  obtain ⟨l,d,m,sz⟩ := entire_cube cov nd
  have ne : l ≠ [] := by
    intro e
    have := (m (zero I)).mpr trivial
    simp [e] at this
  have c := graph_layers l d ne
  simpa [m,sz] using c

def reset (z : Vec (Wire I)) : Vec (Wire I) :=
  xorShear (fun x i => x (i,false) && x (i,true)) z

def clean (z : Vec (Wire I)) := ∀ i, z (.inr i) = false

theorem reset_involution (z : Vec (Wire I)) : reset (reset z) = z :=
  xorShear_involutive _ _

theorem reset_spec (z : Vec (Wire I)) : GraphAnd z ↔ clean (reset z) := by
  constructor
  · intro h i
    change ((z (.inl (i,false)) && z (.inl (i,true))) ^^ z (.inr i)) = false
    rw [h i,Bool.xor_self]
  · intro h i
    have e : ((z (.inl (i,false)) && z (.inl (i,true))) ^^ z (.inr i)) = false := h i
    exact Bool.xor_right_inj.mp (e.trans (Bool.xor_self _).symm)

theorem clean_one : Cover (clean (I:=I)) 1 := by
  apply Cover.leaf
  intro x y z hx hy hz i
  simp [add,hx i,hy i,hz i]

theorem graph_optimum (cov : Covers is) (nd : is.Nodup) :
    Cover (GraphAnd (I:=I)) (2^is.length) ∧
      (∀ k, Cover (GraphAnd (I:=I)) k → 2^is.length ≤ k) ∧
      Cover (clean (I:=I)) 1 :=
  ⟨graph_upper cov nd,fun _ h => graph_barrier cov (graph_exact_count cov nd) h,clean_one⟩
end Joint.Exec
