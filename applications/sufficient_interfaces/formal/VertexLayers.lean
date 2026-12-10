import Product

/-!
Fixing one endpoint of each product makes the whole graph affine on
each slice. The coordinate type and relation need not be finite.
Only the supplied list of covering vertices is finite.
-/
namespace Joint.Exec

def Graph {I : Type} (E : I → I → Prop) [DecidableRel E]
    (z : Vec (Sum I (I × I))) : Prop :=
  ∀ i j, z (.inr (i,j)) =
    (if E i j then z (.inl i) && z (.inl j) else false)

def VertexSet {I : Type} (E : I → I → Prop) (vs : List I) :=
  ∀ i j, E i j → i ∈ vs ∨ j ∈ vs

/-- A list of coordinates suffices if triples agreeing on those bits
are closed under ternary XOR. Repeated coordinates charge empty leaves. -/
theorem cover_by_pins {I A : Type} (pin : I → A) (vs : List I) (P : Vec A → Prop)
    (h : ∀ x y z, P x → P y → P z →
      (∀ i ∈ vs, y (pin i) = x (pin i) ∧ z (pin i) = x (pin i)) →
        P (add (add x y) z)) :
    Cover P (2 ^ vs.length) := by
  induction vs generalizing P with
  | nil =>
    exact Cover.leaf (fun x y z a b c => h x y z a b c (by simp))
  | cons i vs ih =>
    have side (b : Bool) : Cover (fun x => P x ∧ x (pin i) = b) (2 ^ vs.length) := by
      apply ih
      intro x y z hx hy hz eq
      refine ⟨h _ _ _ hx.1 hy.1 hz.1 ?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | ht
        · exact ⟨hy.2.trans hx.2.symm,hz.2.trans hx.2.symm⟩
        · exact eq _ ht
      · simp [add,hx.2,hy.2,hz.2]
    rw [List.length_cons,Nat.pow_succ,Nat.mul_two]
    apply Cover.join (side false) (side true)
    · exact fun _ a b => Bool.false_ne_true (a.2.symm.trans b.2)
    · intro x
      cases hx : x (pin i) <;> simp [hx]

theorem vertex_upper {I : Type} [DecidableEq I] {E : I → I → Prop}
    [DecidableRel E] {vs : List I} (h : VertexSet E vs) :
    Cover (Graph E) (2 ^ vs.length) := by
  apply cover_by_pins Sum.inl vs
  intro x y z hx hy hz eq i j
  simp only [add,hx i j,hy i j,hz i j]
  by_cases e : E i j
  · simp only [if_pos e]
    rcases h i j e with m | m
    · simp only [(eq _ m).1,(eq _ m).2,Bool.xor_self,Bool.false_xor,
        Bool.and_xor_distrib_left]
    · simp only [(eq _ m).1,(eq _ m).2,Bool.xor_self,Bool.false_xor,
        Bool.and_xor_distrib_right]
  · simp [e]

end Joint.Exec
