import MaxSlots
import Copies

/-!
Gap amplification by independent copies. An estimate is a numerical upper
bound on the smallest affine partition size. The strict approximation
factor below is a hypothesis about the estimator, not an algorithm for
finding it. No explicit expansion of the affine leaves is required.
-/
namespace Joint.Exec

variable {I : Type} {m : Nat}

theorem sat_vertex (F : LitForm I m) :
    Sat F ↔ ∃ vs, VertexSet (conflict F) vs ∧ vs.length ≤ 2*m := by
  constructor
  · rintro ⟨x,h⟩
    let pick := fun i => Classical.choose (h i)
    let ws := (List.ofFn (fun i : Fin m => i)).map (fun i => (i,pick i))
    have score : Score F x ws := by
      constructor
      · simpa [ws,List.map_map,Function.comp_def] using copy_numbers_nodup m
      · intro p hp
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
        exact Classical.choose_spec (h i)
    have len : ws.length = m := by simp [ws]
    exact (max_vertex_iff F (2*m)).mpr ⟨x,ws,score,by omega⟩
  · rintro ⟨vs,cover,bound⟩
    have tri (i : Fin m) (a b : Fin 3) (ne : a ≠ b) : (i,a) ∈ vs ∨ (i,b) ∈ vs :=
      cover _ _ ⟨fun e => ne (congrArg Prod.snd e),.inl rfl⟩
    have missing := slot_missing vs bound tri
    let pick := fun i => Classical.choose (missing i)
    have off (i : Fin m) : (i,pick i) ∉ vs := Classical.choose_spec (missing i)
    exact (sat_iff_choices F).mpr ⟨pick,fun i j edge =>
      (cover _ _ edge).elim (off i) (off j)⟩

theorem sat_price [DecidableEq I] (F : LitForm I m) :
    Sat F ↔ ∃ k, Cover (Graph (conflict F)) k ∧ k ≤ 2^(2*m) :=
  (sat_vertex F).trans
    (vertex_iff (slots_cover m) (slots_nd m) (conflict_irrel F) (2*m)).symm

/-- On r disjoint copies, consecutive possible vertex costs give an
affine size ratio of 2^r. An upper estimate accurate within a strict
factor 2^r separates every pair of adjacent thresholds. -/
theorem amplified_vertex {E : I → I → Prop} [DecidableEq I] [DecidableRel E] {is : List I}
    (ci : Covers is) (nd : is.Nodup) (irr : ∀ i, ¬ E i i) (s r z : Nat)
    (upper : ∃ k, Cover (Graph (copies r E)) k ∧ k ≤ z)
    (factor : ∀ k, Cover (Graph (copies r E)) k → z < 2^r * k) :
    (∃ vs, VertexSet E vs ∧ vs.length ≤ s) ↔ z < 2^(r*(s+1)) := by
  constructor
  · rintro ⟨vs,v,b⟩
    obtain ⟨ws,w,len⟩ := copies_up v r
    have u := factor _ (vertex_upper w)
    rw [len,←Nat.pow_add] at u
    apply Nat.lt_of_lt_of_le u
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_succ,Nat.add_comm r]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left r b) _
  · intro small
    apply Classical.byContradiction
    intro no
    have floor (vs : List I) (v : VertexSet E vs) : s+1 ≤ vs.length :=
      Nat.lt_of_not_ge (fun h => no ⟨vs,v,h⟩)
    obtain ⟨js,hj,dj,_⟩ := copies_list ci nd r
    obtain ⟨k,c,b⟩ := upper
    have lb := vertex_lower hj dj (copies_irrefl irr r) (copies_low floor r) c
    exact Nat.not_lt_of_ge (Nat.le_trans lb b) small

theorem sat_estimate [DecidableEq I] (F : LitForm I m) (r z : Nat)
    (upper : ∃ k, Cover (Graph (copies r (conflict F))) k ∧ k ≤ z)
    (factor : ∀ k, Cover (Graph (copies r (conflict F))) k → z < 2^r * k) :
    Sat F ↔ z < 2^(r*(2*m+1)) :=
  (sat_vertex F).trans
    (amplified_vertex (slots_cover m) (slots_nd m) (conflict_irrel F) (2*m) r z upper factor)

theorem max_estimate [DecidableEq I] (F : LitForm I m) (s r z : Nat)
    (upper : ∃ k, Cover (Graph (copies r (conflict F))) k ∧ k ≤ z)
    (factor : ∀ k, Cover (Graph (copies r (conflict F))) k → z < 2^r * k) :
    (∃ x ws, Score F x ws ∧ 3*m ≤ ws.length + s) ↔ z < 2^(r*(s+1)) :=
  (max_vertex_iff F s).symm.trans
    (amplified_vertex (slots_cover m) (slots_nd m) (conflict_irrel F) s r z upper factor)

/-- Integer decoding of a single estimate. Strictness forces a positive
copy count, and any possible upper bound is positive. -/
theorem decode_vertex {E : I → I → Prop} [DecidableEq I] [DecidableRel E] {is : List I}
    (ci : Covers is) (nd : is.Nodup) (irr : ∀ i, ¬ E i i) (r z : Nat)
    (upper : ∃ k, Cover (Graph (copies r E)) k ∧ k ≤ z)
    (factor : ∀ k, Cover (Graph (copies r E)) k → z < 2^r * k) :
    ∃ vs, VertexSet E vs ∧ vs.length = z.log2 / r ∧
      ∀ ws, VertexSet E ws → vs.length ≤ ws.length := by
  have test := fun s => amplified_vertex ci nd irr s r z upper factor
  obtain ⟨k,c,b⟩ := upper
  have rp : 0 < r := by
    by_cases e : r = 0
    · have h := factor k c
      rw [e,Nat.pow_zero,Nat.one_mul] at h
      omega
    · omega
  have zn : z ≠ 0 := by
    obtain ⟨js,hj,dj,_⟩ := copies_list ci nd r
    have lb : 2^0 ≤ k :=
      vertex_lower hj dj (copies_irrefl irr r) (fun _ _ => Nat.zero_le _) c
    omega
  have exactTest (s : Nat) :
      (∃ vs, VertexSet E vs ∧ vs.length ≤ s) ↔ z.log2 / r ≤ s := by
    rw [test s,←Nat.log2_lt zn,Nat.mul_comm r,←Nat.div_lt_iff_lt_mul rp]
    omega
  obtain ⟨vs,v,cap⟩ := (exactTest _).mpr (Nat.le_refl _)
  have low (ws : List I) (w : VertexSet E ws) : z.log2 / r ≤ ws.length :=
    (exactTest _).mp ⟨ws,w,Nat.le_refl _⟩
  exact ⟨vs,v,Nat.le_antisymm cap (low vs v),fun ws w => Nat.le_trans cap (low ws w)⟩

/-- The same integer calculation recovers the maximum number of true
clauses. Existence of a maximizing assignment does not supply an efficient
method to recover the assignment from the numerical estimate. -/
theorem decode_max [DecidableEq I] (F : LitForm I m) (r z : Nat)
    (upper : ∃ k, Cover (Graph (copies r (conflict F))) k ∧ k ≤ z)
    (factor : ∀ k, Cover (Graph (copies r (conflict F))) k → z < 2^r * k) :
    ∃ x ws, Score F x ws ∧ ws.length = 3*m - z.log2 / r ∧
      ∀ y us, Score F y us → us.length ≤ ws.length := by
  obtain ⟨vs,v,e,minimal⟩ :=
    decode_vertex (slots_cover m) (slots_nd m) (conflict_irrel F) r z upper factor
  obtain ⟨x,ws,h,lower⟩ := score_of_vertex v
  have cap (y : Vec I) (us : List (Slot m)) (s : Score F y us) : us.length + vs.length ≤ 3*m := by
    obtain ⟨ts,t,total⟩ := vertex_of_score s
    have := minimal ts t
    omega
  have := cap x ws h
  exact ⟨x,ws,h,by omega,fun y us s => by have := cap y us s; omega⟩

end Joint.Exec
