import VertexExact

/-!
Each literal position is a vertex. Distinct positions in the same
clause conflict, as do opposite requirements on a single variable.
Repetitions and tautological clauses are allowed.
-/
namespace Joint.Exec
abbrev LitForm (I : Type) (m : Nat) := Fin m → Fin 3 → I × Bool
abbrev Slot (m : Nat) := Fin m × Fin 3

variable {I : Type} {m : Nat}

def Sat (F : LitForm I m) : Prop :=
  ∃ x : Vec I, ∀ i, ∃ j, x (F i j).1 = (F i j).2

def conflict (F : LitForm I m) (a b : Slot m) : Prop :=
  a ≠ b ∧ (a.1 = b.1 ∨
    ((F a.1 a.2).1 = (F b.1 b.2).1 ∧ (F a.1 a.2).2 ≠ (F b.1 b.2).2))

instance [DecidableEq I] (F : LitForm I m) : DecidableRel (conflict F) :=
  fun a b => by unfold conflict; infer_instance

theorem conflict_irrel (F : LitForm I m) : ∀ a, ¬ conflict F a a :=
  fun _ h => h.1 rfl

theorem conflict_symm (F : LitForm I m) {a b : Slot m} (h : conflict F a b) :
    conflict F b a := by
  refine ⟨Ne.symm h.1,?_⟩
  rcases h.2 with e | ⟨e,n⟩
  · exact .inl e.symm
  · exact .inr ⟨e.symm, Ne.symm n⟩

theorem sat_iff_choices (F : LitForm I m) :
    Sat F ↔ ∃ pick : Fin m → Fin 3, ∀ i j, ¬ conflict F (i,pick i) (j,pick j) := by
  constructor
  · rintro ⟨x,h⟩
    let pick := fun i => Classical.choose (h i)
    have ok (i) : x (F i (pick i)).1 = (F i (pick i)).2 := Classical.choose_spec (h i)
    refine ⟨pick,?_⟩
    rintro i j ⟨ne,(e|⟨e,n⟩)⟩
    · change i = j at e
      exact ne (congrArg (fun u => (u,pick u)) e)
    · exact n ((ok i).symm.trans ((congrArg x e).trans (ok j)))
  · rintro ⟨pick,h⟩
    classical
    let pos (a : I) := ∃ j, (F j (pick j)).1 = a ∧ (F j (pick j)).2 = true
    refine ⟨fun a => decide (pos a), fun i => ⟨pick i,?_⟩⟩
    by_cases yes : (F i (pick i)).2 = true
    · exact (decide_eq_true (show pos (F i (pick i)).1 from ⟨i,rfl,yes⟩)).trans yes.symm
    · have no : ¬ pos (F i (pick i)).1 := by
        rintro ⟨j,e,t⟩
        have diff : (F i (pick i)).2 ≠ (F j (pick j)).2 := fun u => yes (u.trans t)
        apply h i j
        refine ⟨?_, .inr ⟨e.symm,diff⟩⟩
        intro same
        exact diff (congrArg (fun s : Slot m => (F s.1 s.2).2) same)
      exact (decide_eq_false no).trans (Bool.eq_false_iff.mpr yes).symm

end Joint.Exec
