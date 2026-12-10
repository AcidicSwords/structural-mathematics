import ProjectionCost
import PivotProjection
import VertexLayers

namespace Joint.Exec
variable {I : Type} [DecidableEq I] {E : I → I → Prop} [DecidableRel E]
variable {is : List I} {k t : Nat}

def edgeMap (E : I → I → Prop) [DecidableRel E] (x : Vec I) (p : I × I) :=
  if E p.1 p.2 then x p.1 && x p.2 else false

omit [DecidableEq I] in
theorem graph_eq (E : I → I → Prop) [DecidableRel E] :
    Graph E = FunctionGraph (edgeMap E) := by
  funext z
  apply propext
  exact ⟨fun h => funext (fun p => h p.1 p.2),fun h i j => congrFun h (i,j)⟩

omit [DecidableEq I] [DecidableRel E] in
private theorem partition_length (xs : List I) (p : I → Bool) :
    (xs.filter p).length + (xs.filter fun i => !(p i)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
      if_true,Bool.false_eq_true,if_false,List.length_cons] <;> omega

/-- Every affine patch exposes an actual vertex cover. -/
theorem vertex_of_flat (ci : Covers is) (irr : ∀ i, ¬ E i i)
    {P : Vec I → Prop} (hp : Flat P) (ne : ∃ x, P x) (aff : AffineOn (edgeMap E) P) :
    ∃ vs, VertexSet E vs ∧ vs.length + dim is (dir P) ≤ is.length := by
  obtain ⟨l,nd,diml,onto⟩ := projection_basis is ci hp ne
  let p (i : I) := decide (i ∈ l)
  refine ⟨is.filter (fun i => !(p i)),?_,?_⟩
  · intro i j e
    by_cases hi : i ∈ l
    · by_cases hj : j ∈ l
      · have diff : i ≠ j := fun a => irr j (a ▸ e)
        obtain ⟨x,px,x0⟩ := onto (zero _)
        obtain ⟨y,py,y0⟩ := onto (unitBit i)
        obtain ⟨z,pz,z0⟩ := onto (unitBit j)
        have eq := congrFun (aff x y z px py pz) (i,j)
        simp [edgeMap,add,e,x0 i hi,x0 j hj,y0 i hi,y0 j hj,z0 i hi,z0 j hj,
          zero,unitBit,diff,Ne.symm diff] at eq
      · exact .inr (List.mem_filter.mpr ⟨ci j,by simp [p,hj]⟩)
    · exact .inl (List.mem_filter.mpr ⟨ci i,by simp [p,hi]⟩)
  · have b : l.length ≤ (is.filter p).length :=
      list_count_bound nd (fun i hi => List.mem_filter.mpr ⟨ci i,decide_eq_true hi⟩)
    have tot := partition_length is p
    omega

theorem vertex_lower (ci : Covers is) (nd : is.Nodup) (irr : ∀ i, ¬ E i i)
    (lower : ∀ vs, VertexSet E vs → t ≤ vs.length)
    (cv : Cover (Graph E) k) : 2^t ≤ k := by
  have ti := lower is (fun i _ _ => Or.inl (ci i))
  rw [graph_eq] at cv
  have b : 2^is.length ≤ k * 2^(is.length-t) := by
    refine graph_cost ci nd ?_ cv
    intro P hp ne h
    obtain ⟨vs,c,s⟩ := vertex_of_flat ci irr hp ne h
    have := lower vs c
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (is.length-t))
  rw [←Nat.pow_add, Nat.add_sub_of_le ti]
  exact b

/-- Threshold equivalence. A vertex certificate always exists when
any disjoint affine partition fits the specified power-of-two budget. -/
theorem vertex_iff (ci : Covers is) (nd : is.Nodup) (irr : ∀ i, ¬ E i i) (s : Nat) :
    (∃ k, Cover (Graph E) k ∧ k ≤ 2^s) ↔ (∃ vs, VertexSet E vs ∧ vs.length ≤ s) := by
  constructor
  · rintro ⟨k,c,b⟩
    apply Classical.byContradiction
    intro no
    have floor (vs : List I) (h : VertexSet E vs) : s+1 ≤ vs.length :=
      Nat.lt_of_not_ge (fun e => no ⟨vs,h,e⟩)
    have z := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_trans (vertex_lower ci nd irr floor c) b)
    omega
  · rintro ⟨vs,h,w⟩
    exact ⟨_,vertex_upper h,Nat.pow_le_pow_right (by decide) w⟩

theorem vertex_optimum (ci : Covers is) (nd : is.Nodup) (irr : ∀ i, ¬ E i i)
    {vs : List I} (h : VertexSet E vs) (opt : ∀ v, VertexSet E v → vs.length ≤ v.length) :
    Cover (Graph E) (2^vs.length) ∧ ∀ k, Cover (Graph E) k → 2^vs.length ≤ k :=
  ⟨vertex_upper h,fun _ c => vertex_lower ci nd irr opt c⟩
end Joint.Exec
