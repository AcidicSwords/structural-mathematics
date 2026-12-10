import Noise
import SatCost
namespace Joint.Exec
variable {I : Type} {is : List I} {E : I → I → Prop} [DecidableRel E]

theorem edge_quadratic (p : I × I) : QuadBit (fun x => edgeMap E x p) := by
  by_cases h : E p.1 p.2
  · simpa only [edgeMap,if_pos h] using quad_bit_prod (aff_bit_input p.1) (aff_bit_input p.2)
  · simpa only [edgeMap,if_neg h] using (quad_of_aff (I := I) (aff_bit_const false))

def ApproxEdge (E : I → I → Prop) [DecidableRel E] (n k : Nat) :=
  ∃ (g : Vec I → Vec (I × I)) (b : Nat), AffineRegions g (fun _ => True) k ∧
    HasCount (ErrorSet (fun _ => True) (edgeMap E) g) b ∧ 8*b ≤ 2^n

theorem exact_to_approx {n k : Nat} (cv : Cover (Graph E) k) : ApproxEdge E n k := by
  rw [graph_eq] at cv
  exact ⟨edgeMap E,0,graph_cover_iff.mp cv,
    hasCount_empty (by rintro ⟨_,_,bad⟩; exact bad rfl),Nat.zero_le _⟩

variable [DecidableEq I]

theorem robust_lower (ci : Covers is) (nd : is.Nodup) (irr : ∀ i, ¬ E i i)
    {s k : Nat} (floor : ∀ vs, VertexSet E vs → s+1 ≤ vs.length)
    (cv : ApproxEdge E is.length k) : 2^s < k := by
  obtain ⟨g,b,r,h,e⟩ := cv
  have ti := floor is (fun i _ _ => Or.inl (ci i))
  have cap (A : Vec I → Prop) (flat : Flat A) (ne : ∃ x, A x) (af : AffineOn (edgeMap E) A) :
      dim is (dir A) ≤ is.length-(s+1) := by
    obtain ⟨vs,c,a⟩ := vertex_of_flat ci irr flat ne af
    have := floor vs c
    omega
  obtain ⟨h₁,h₂⟩ := noisy_regions ci edge_quadratic cap r (entire_cube ci nd) h
  apply Nat.lt_of_not_ge
  intro small
  have d := Nat.mul_le_mul_right (2^(is.length-(s+1))) small
  have eq : 2^is.length = 2^s * 2^(is.length-(s+1)) * 2 := by
    rw [←Nat.pow_add,←Nat.pow_succ]
    congr 1
    omega
  have := Nat.two_pow_pos is.length
  omega

theorem robust_vertex (ci : Covers is) (nd : is.Nodup) (irr : ∀ i, ¬ E i i) (s : Nat) :
    (∃ k, ApproxEdge E is.length k ∧ k ≤ 2^s) ↔ (∃ vs, VertexSet E vs ∧ vs.length ≤ s) := by
  constructor
  · rintro ⟨k,c,b⟩
    apply Classical.byContradiction
    intro no
    exact Nat.not_lt_of_ge b (robust_lower ci nd irr (s := s)
      (fun vs v => Nat.lt_of_not_ge (fun h => no ⟨vs,v,h⟩)) c)
  · intro h
    obtain ⟨k,c,b⟩ := (vertex_iff ci nd irr s).mpr h
    exact ⟨k,exact_to_approx c,b⟩

theorem robust_sat {m : Nat} (F : LitForm I m) :
    Sat F ↔ ∃ k, ApproxEdge (conflict F) (3*m) k ∧ k ≤ 2^(2*m) := by
  rw [←slots_len m]
  exact (sat_vertex F).trans (robust_vertex (slots_cover m) (slots_nd m) (conflict_irrel F) _).symm

theorem robust_max {m : Nat} (F : LitForm I m) (s : Nat) :
    (∃ k, ApproxEdge (conflict F) (3*m) k ∧ k ≤ 2^s) ↔
      ∃ x ws, Score F x ws ∧ 3*m ≤ ws.length + s := by
  have h := robust_vertex (slots_cover m) (slots_nd m) (conflict_irrel F) s
  rw [slots_len] at h
  exact h.trans (max_vertex_iff F s)

/-- One and the same estimate may tolerate errors in the table
and multiplicative error in the number of pieces. -/
theorem robust_estimate {m : Nat} (F : LitForm I m) (s r z : Nat)
    (upper : ∃ k, ApproxEdge (copies (r+1) (conflict F)) ((r+1)*(3*m)) k ∧ k ≤ z)
    (factor : ∀ k, ApproxEdge (copies (r+1) (conflict F)) ((r+1)*(3*m)) k → z ≤ 2^r*k) :
    (∃ x ws, Score F x ws ∧ 3*m ≤ ws.length + s) ↔ z ≤ 2^((r+1)*s + r) := by
  rw [←max_vertex_iff]
  constructor
  · rintro ⟨vs,v,b⟩
    obtain ⟨ws,w,h⟩ := copies_up v (r+1)
    have a := factor _ (exact_to_approx (vertex_upper w))
    rw [h,←Nat.pow_add,Nat.add_comm r] at a
    exact Nat.le_trans a (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_left _ b) r))
  · intro small
    apply Classical.byContradiction
    intro no
    have floor (vs : List (Slot m)) (v : VertexSet (conflict F) vs) : s+1 ≤ vs.length :=
      Nat.lt_of_not_ge (fun h => no ⟨vs,v,h⟩)
    obtain ⟨js,hj,dj,len⟩ := copies_list (slots_cover m) (slots_nd m) (r+1)
    rw [slots_len] at len
    obtain ⟨k,c,b⟩ := upper
    rw [←len] at c
    have fl := copies_low floor (r+1)
    rw [Nat.mul_succ,←Nat.add_assoc] at fl
    exact Nat.not_lt_of_ge (Nat.le_trans b small)
      (robust_lower hj dj (copies_irrefl (conflict_irrel F) (r+1)) fl c)
end Joint.Exec
