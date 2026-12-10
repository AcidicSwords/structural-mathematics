import Robust

/-!
The endpoint 1/4 cannot be included in an affine-approximation threshold
equivalence, even on one edge. The strict result is in Near.
-/
namespace Joint.Exec

def oneEdge (i j : Bool) : Prop := i = false ∧ j = true

instance : DecidableRel oneEdge := fun _ _ => by unfold oneEdge; infer_instance

theorem edge_error_one :
    HasCount (ErrorSet (fun _ => True) (edgeMap oneEdge) (fun _ => zero _)) 1 := by
  refine ⟨[fun _ => true], by simp, ?_, rfl⟩
  intro x
  rw [List.mem_singleton]
  constructor
  · intro e
    refine ⟨trivial,?_⟩
    intro same
    have h := congrFun same (false,true)
    rw [e] at h
    exact Bool.false_ne_true h.symm
  · rintro ⟨_,bad⟩
    have both : (x false && x true) = true := by
      cases off : (x false && x true) with
      | true => rfl
      | false => exact False.elim (by
          apply bad
          funext p
          obtain ⟨i,j⟩ := p
          by_cases h : oneEdge i j
          · change i = false ∧ j = true at h
            rw [h.1,h.2]
            exact off
          · simp [edgeMap,h,zero])
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp both
    funext i
    cases i
    · exact l
    · exact r

theorem oneEdge_exact :
    Cover (Graph oneEdge) 2 ∧ ¬ ∃ k, Cover (Graph oneEdge) k ∧ k ≤ 1 := by
  have h : VertexSet oneEdge [false] := fun i _ e => .inl (by simp [e.1])
  refine ⟨vertex_upper h,?_⟩
  intro c
  have cov : Covers [false,true] := by unfold Covers; decide
  have irr : ∀ i, ¬oneEdge i i := by decide
  obtain ⟨vs,v,b⟩ := (vertex_iff cov (by decide) irr 0).mp c
  have emp := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero b)
  have mem := v false true ⟨rfl,rfl⟩
  simp [emp] at mem

theorem quarter_edge :
    HasCount (fun _ : Vec Bool => True) 4 ∧
    AffineRegions (fun _ : Vec Bool => zero (Bool × Bool)) (fun _ => True) 1 ∧
    HasCount (ErrorSet (fun _ => True) (edgeMap oneEdge) (fun _ => zero _)) 1 ∧
    Cover (Graph oneEdge) 2 ∧ ¬ ∃ k, Cover (Graph oneEdge) k ∧ k ≤ 1 :=
  ⟨entire_cube (is := [false,true]) (by unfold Covers; decide) (by decide),
    .leaf (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => rfl),
    edge_error_one,oneEdge_exact⟩

end Joint.Exec
