import VertexExact

/-!
Counting the complement of a vertex cover of disjoint triangles.
Nothing requires the supplied cover list to be duplicate-free. A budget
of two slots per triangle forces exactly one omitted slot in every row.
-/
namespace Joint.Exec

def slotList (m : Nat) : List (Fin m × Fin 3) :=
  List.ofFn fun j : Fin (3*m) => (⟨j.val / 3, by omega⟩,⟨j.val % 3,by omega⟩)

theorem slots_cover (m : Nat) : Covers (slotList m) := by
  rintro ⟨i,a⟩
  refine List.mem_ofFn.mpr ⟨⟨3*i.val + a.val,by omega⟩,?_⟩
  apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

private theorem enumerated_nd {n : Nat} {A : Type} (f : Fin n → A)
    (inj : ∀ i j, f i = f j → i = j) : (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨i,h⟩ := List.mem_ofFn.mp h
      exact Fin.succ_ne_zero i (inj _ _ h)
    · exact ih _ (fun i j h => Fin.succ_inj.mp (inj _ _ h))

theorem slots_nd (m : Nat) : (slotList m).Nodup := by
  apply enumerated_nd
  intro i j h
  have div := congrArg (fun p => p.1.val) h
  have rem := congrArg (fun p => p.2.val) h
  dsimp only at div rem
  apply Fin.ext
  omega

theorem slots_len (m : Nat) : (slotList m).length = 3*m := List.length_ofFn

theorem omitted_rows {m : Nat} (vs : List (Fin m × Fin 3))
    (clique : ∀ (i : Fin m) (a b : Fin 3), a ≠ b → (i,a) ∈ vs ∨ (i,b) ∈ vs) :
    ∃ ws : List (Fin m × Fin 3), (∀ p ∈ ws, p ∉ vs) ∧
      3*m ≤ vs.length + ws.length ∧ (ws.map Prod.fst).Nodup := by
  let ws := (slotList m).filter fun p => decide (p ∉ vs)
  have omitted (p : Fin m × Fin 3) (h : p ∈ ws) : p ∉ vs :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have cover : (slotList m).length ≤ (vs ++ ws).length := by
    apply list_count_bound (slots_nd m)
    intro p hp
    apply List.mem_append.mpr
    by_cases h : p ∈ vs
    · exact .inl h
    · exact .inr (List.mem_filter.mpr ⟨hp,decide_eq_true h⟩)
  rw [slots_len,List.length_append] at cover
  have nd : ws.Nodup := List.Pairwise.filter _ (slots_nd m)
  have rows : (ws.map Prod.fst).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    rintro ⟨i,a⟩ ⟨j,b⟩ hi hj diff eq
    change i = j at eq
    subst j
    have ne : a ≠ b := fun e => diff (e ▸ rfl)
    exact (clique i a b ne).elim (omitted _ hi) (omitted _ hj)
  exact ⟨ws,omitted,cover,rows⟩

theorem slot_floor {m : Nat} (vs : List (Fin m × Fin 3))
    (clique : ∀ (i : Fin m) (a b : Fin 3), a ≠ b → (i,a) ∈ vs ∨ (i,b) ∈ vs) :
    2*m ≤ vs.length := by
  obtain ⟨ws,_,cover,rows⟩ := omitted_rows vs clique
  have cap : (ws.map Prod.fst).length ≤ (List.ofFn (fun j : Fin m => j)).length :=
    list_count_bound rows (fun j _ => List.mem_ofFn.mpr ⟨j,rfl⟩)
  rw [List.length_map,List.length_ofFn] at cap
  omega

theorem slot_missing {m : Nat} (vs : List (Fin m × Fin 3)) (bound : vs.length ≤ 2*m)
    (clique : ∀ (i : Fin m) (a b : Fin 3), a ≠ b → (i,a) ∈ vs ∨ (i,b) ∈ vs) :
    ∀ i : Fin m, ∃ a : Fin 3, (i,a) ∉ vs := by
  obtain ⟨ws,omitted,cover,rows⟩ := omitted_rows vs clique
  intro i
  have seen : i ∈ ws.map Prod.fst := by
    apply Decidable.byContradiction
    intro absent
    have longer := List.nodup_cons.mpr ⟨absent,rows⟩
    have cap : (i :: ws.map Prod.fst).length ≤ (List.ofFn (fun j : Fin m => j)).length :=
      list_count_bound longer (fun j _ => List.mem_ofFn.mpr ⟨j,rfl⟩)
    rw [List.length_cons,List.length_map,List.length_ofFn] at cap
    omega
  obtain ⟨⟨j,a⟩,h,rfl⟩ := List.mem_map.mp seen
  exact ⟨a,omitted _ h⟩

end Joint.Exec
