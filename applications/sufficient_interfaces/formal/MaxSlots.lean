import SatGraph
import SlotSize

/-!
MAX-3-SAT as an exact affine partition problem. A score witness gives
one true literal from each claimed clause. Only distinct clauses count.
For m clauses and best score r, the minimum number of affine pieces in
the graph of the conflict products equals 2^(3*m-r).
-/
namespace Joint.Exec
variable {I : Type} {m : Nat}

def Score (F : LitForm I m) (x : Vec I) (ws : List (Slot m)) : Prop :=
  (ws.map Prod.fst).Nodup ∧ ∀ p ∈ ws, x (F p.1 p.2).1 = (F p.1 p.2).2

private theorem equal_slot {ws : List (Slot m)} (nd : (ws.map Prod.fst).Nodup)
    {p q : Slot m} (hp : p ∈ ws) (hq : q ∈ ws) (e : p.1 = q.1) : p = q := by
  induction ws with
  | nil => cases hp
  | cons a ws ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hp with ep | hp
    · subst p
      rcases List.mem_cons.mp hq with eq | hq
      · exact eq.symm
      · exact False.elim (out (e.symm ▸ List.mem_map_of_mem hq))
    · rcases List.mem_cons.mp hq with eq | hq
      · subst q
        exact False.elim (out (e ▸ List.mem_map_of_mem hp))
      · exact ih tail hp hq

theorem score_of_vertex {F : LitForm I m} {vs : List (Slot m)}
    (cover : VertexSet (conflict F) vs) :
    ∃ x ws, Score F x ws ∧ 3*m ≤ ws.length + vs.length := by
  have tri (i : Fin m) (a b : Fin 3) (ne : a ≠ b) : (i,a) ∈ vs ∨ (i,b) ∈ vs :=
    cover _ _ ⟨fun e => ne (congrArg Prod.snd e),.inl rfl⟩
  obtain ⟨ws,omitted,size,nd⟩ := omitted_rows vs tri
  classical
  let pos (i : I) := ∃ p ∈ ws, (F p.1 p.2).1 = i ∧ (F p.1 p.2).2 = true
  refine ⟨fun i => decide (pos i),ws,⟨nd,?_⟩,by omega⟩
  intro p hp
  by_cases yes : (F p.1 p.2).2 = true
  · exact (decide_eq_true (show pos (F p.1 p.2).1 from ⟨p,hp,rfl,yes⟩)).trans yes.symm
  · have no : ¬ pos (F p.1 p.2).1 := by
      rintro ⟨q,hq,eq,t⟩
      have opp : (F p.1 p.2).2 ≠ (F q.1 q.2).2 := fun e => yes (e.trans t)
      have diff : p ≠ q := fun e => opp (congrArg (fun a : Slot m => (F a.1 a.2).2) e)
      exact (cover p q ⟨diff,.inr ⟨eq.symm,opp⟩⟩).elim (omitted _ hp) (omitted _ hq)
    exact (decide_eq_false no).trans (Bool.eq_false_iff.mpr yes).symm

theorem vertex_of_score {F : LitForm I m} {x : Vec I} {ws : List (Slot m)}
    (h : Score F x ws) :
    ∃ vs, VertexSet (conflict F) vs ∧ ws.length + vs.length = 3*m := by
  let vs := (slotList m).filter fun p => decide (p ∉ ws)
  have mem (p : Slot m) : p ∈ vs ↔ p ∉ ws :=
    ⟨fun e => of_decide_eq_true (List.mem_filter.mp e).2,
      fun n => List.mem_filter.mpr ⟨slots_cover m p,decide_eq_true n⟩⟩
  have nd : (ws ++ vs).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨?_,List.Pairwise.filter _ (slots_nd m),?_⟩
    · apply List.Pairwise.imp _ (List.pairwise_map.mp h.1)
      exact fun ne e => ne (congrArg Prod.fst e)
    · intro p hp q hq eq
      exact (mem q).mp hq (eq ▸ hp)
  refine ⟨vs,?_,?_⟩
  · intro p q edge
    by_cases hp : p ∈ ws
    · by_cases hq : q ∈ ws
      · exfalso
        rcases edge with ⟨ne,same | ⟨eq,opp⟩⟩
        · exact ne (equal_slot h.1 hp hq same)
        · exact opp ((h.2 p hp).symm.trans ((congrArg x eq).trans (h.2 q hq)))
      · exact .inr ((mem q).mpr hq)
    · exact .inl ((mem p).mpr hp)
  · have a := list_count_bound nd (fun p _ => slots_cover m p)
    have b : (slotList m).length ≤ (ws ++ vs).length := by
      apply list_count_bound (slots_nd m)
      intro p _
      apply List.mem_append.mpr
      by_cases hp : p ∈ ws
      · exact .inl hp
      · exact .inr ((mem p).mpr hp)
    rw [←List.length_append,←slots_len]
    exact Nat.le_antisymm a b

theorem max_vertex_iff (F : LitForm I m) (s : Nat) :
    (∃ vs, VertexSet (conflict F) vs ∧ vs.length ≤ s) ↔
      ∃ x ws, Score F x ws ∧ 3*m ≤ ws.length + s := by
  constructor
  · rintro ⟨vs,h,b⟩
    obtain ⟨x,ws,score,size⟩ := score_of_vertex h
    exact ⟨x,ws,score,by omega⟩
  · rintro ⟨x,ws,h,b⟩
    obtain ⟨vs,v,size⟩ := vertex_of_score h
    exact ⟨vs,v,by omega⟩

theorem max_cover_iff [DecidableEq I] (F : LitForm I m) (s : Nat) :
    (∃ k, Cover (Graph (conflict F)) k ∧ k ≤ 2^s) ↔
      ∃ x ws, Score F x ws ∧ 3*m ≤ ws.length + s :=
  (vertex_iff (slots_cover m) (slots_nd m) (conflict_irrel F) s).trans (max_vertex_iff F s)

theorem max_cover_optimum [DecidableEq I] {F : LitForm I m} {x : Vec I} {ws : List (Slot m)}
    (h : Score F x ws) (best : ∀ y zs, Score F y zs → zs.length ≤ ws.length) :
    Cover (Graph (conflict F)) (2^(3*m - ws.length)) ∧
      ∀ k, Cover (Graph (conflict F)) k → 2^(3*m - ws.length) ≤ k := by
  obtain ⟨vs,v,size⟩ := vertex_of_score h
  have sz : 3*m - ws.length = vs.length := by omega
  rw [sz]
  apply vertex_optimum (slots_cover m) (slots_nd m) (conflict_irrel F) v
  intro us u
  obtain ⟨y,zs,score,bound⟩ := score_of_vertex u
  have := best y zs score
  omega

theorem score_le {F : LitForm I m} {x : Vec I} {ws : List (Slot m)} (h : Score F x ws) :
    ws.length ≤ m := by
  have cap : (ws.map Prod.fst).length ≤ (List.ofFn fun i : Fin m => i).length :=
    list_count_bound h.1 (fun i _ => List.mem_ofFn.mpr ⟨i,rfl⟩)
  rw [List.length_map,List.length_ofFn] at cap
  exact cap

/-- A best witness exists for every formula. This uses only boundedness of
the attainable scores and does not require a finite variable universe. -/
theorem best_score_exists (F : LitForm I m) :
    ∃ x ws, Score F x ws ∧ ∀ y zs, Score F y zs → zs.length ≤ ws.length := by
  classical
  have best (n : Nat) (le : ∀ x ws, Score F x ws → ws.length ≤ n) :
      ∃ x ws, Score F x ws ∧ ∀ y zs, Score F y zs → zs.length ≤ ws.length := by
    induction n with
    | zero =>
      exact ⟨zero I,[],by simp [Score],le⟩
    | succ n ih =>
      by_cases atTop : ∃ x ws, Score F x ws ∧ ws.length = n+1
      · obtain ⟨x,ws,h,e⟩ := atTop
        exact ⟨x,ws,h,fun y zs hy => by rw [e]; exact le y zs hy⟩
      · apply ih
        intro x ws h
        have low : ws.length ≠ n+1 := fun e => atTop ⟨x,ws,h,e⟩
        have := le x ws h
        omega
  exact best m (fun _ _ h => score_le h)

theorem score_and_optimum [DecidableEq I] (F : LitForm I m) :
    ∃ x ws, Score F x ws ∧ (∀ y zs, Score F y zs → zs.length ≤ ws.length) ∧
      Cover (Graph (conflict F)) (2^(3*m - ws.length)) ∧
      ∀ k, Cover (Graph (conflict F)) k → 2^(3*m - ws.length) ≤ k := by
  obtain ⟨x,ws,h,best⟩ := best_score_exists F
  exact ⟨x,ws,h,best,max_cover_optimum h best⟩

end Joint.Exec
