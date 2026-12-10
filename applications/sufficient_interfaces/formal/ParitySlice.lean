import Robust

/-!
On a prescribed parity slice each internal edge product is either a
coordinate projection (equal bits) or zero (opposite bits). External
products vanish by the prescribed support.
-/
namespace Joint.Exec

variable {I : Type}

def ParitySlice (E : I → I → Prop) (l : List I) (c : Vec (I × I)) (z : Vec I) :=
  Free l z ∧ ∀ i ∈ l, ∀ j ∈ l, E i j → (z i ^^ z j) = c (i,j)

theorem parity_flat (E : I → I → Prop) (l : List I) (c : Vec (I × I)) :
    Flat (ParitySlice E l c) := by
  intro x y z hx hy hz
  refine ⟨free_flat l x y z hx.1 hy.1 hz.1,?_⟩
  intro i hi j hj e
  have shuffle : ∀ a b d f g h : Bool,
      ((a ^^ b ^^ d) ^^ (f ^^ g ^^ h)) = ((a ^^ f) ^^ (b ^^ g) ^^ (d ^^ h)) := by decide
  simp only [add,shuffle (x i) (y i) (z i) (x j) (y j) (z j),
    hx.2 i hi j hj e,hy.2 i hi j hj e,hz.2 i hi j hj e,Bool.xor_self,Bool.false_xor]

theorem parity_affine (E : I → I → Prop) [DecidableRel E] (l : List I) (c : Vec (I × I)) :
    AffineOn (edgeMap E) (ParitySlice E l c) := by
  intro x y z hx hy hz
  funext p
  obtain ⟨i,j⟩ := p
  by_cases e : E i j
  · by_cases hi : i ∈ l
    · by_cases hj : j ∈ l
      · have affine : ∀ a b d f g h r : Bool, (a ^^ f) = r → (b ^^ g) = r → (d ^^ h) = r →
            ((a ^^ b ^^ d) && (f ^^ g ^^ h)) = ((a && f) ^^ (b && g) ^^ (d && h)) := by decide
        simp only [add,edgeMap,if_pos e]
        exact affine _ _ _ _ _ _ _ (hx.2 i hi j hj e) (hy.2 i hi j hj e) (hz.2 i hi j hj e)
      · simp [add,edgeMap,e,hx.1 j hj,hy.1 j hj,hz.1 j hj]
    · simp [add,edgeMap,e,hx.1 i hi,hy.1 i hi,hz.1 i hi]
  · simp [add,edgeMap,e]

theorem parity_size [DecidableEq I] {E : I → I → Prop} [DecidableRel E]
    {is : List I} {s : Nat} (ci : Covers is) (irr : ∀ i, ¬ E i i)
    (floor : ∀ vs, VertexSet E vs → s ≤ vs.length) (l : List I) (c : Vec (I × I)) :
    ∃ n, HasCount (ParitySlice E l c) n ∧ n ≤ 2^(is.length-s) := by
  classical
  by_cases ne : ∃ x, ParitySlice E l c x
  · have flat := parity_flat E l c
    obtain ⟨vs,v,b⟩ := vertex_of_flat ci irr flat ne (parity_affine E l c)
    have := floor vs v
    exact ⟨_,flat_count ci flat ne,Nat.pow_le_pow_right (by decide) (by omega)⟩
  · exact ⟨0,hasCount_empty ne,Nat.zero_le _⟩

end Joint.Exec
