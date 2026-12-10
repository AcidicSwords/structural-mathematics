import SatGraph

/-!
Self-reduction from preserving at least one completion. The selector
has a contract only at viable prefixes shorter than the horizon. A final
independent check prevents false acceptance for any total selector.
-/
namespace Joint.Exec

abbrev Picks := List (Fin 3)

def Viable (good : Picks → Prop) (xs : Picks) : Prop :=
  ∃ tail, good (xs ++ tail)

def Preserves (good : Picks → Prop) (m : Nat) (step : Picks → Fin 3) : Prop :=
  ∀ xs, Viable good xs → xs.length < m → Viable good (xs ++ [step xs])

def greedy (step : Picks → Fin 3) : Nat → Picks
  | 0 => []
  | t+1 =>
    let xs := greedy step t
    xs ++ [step xs]

variable {I : Type} {m : Nat} {good : Picks → Prop} {step : Picks → Fin 3}

theorem greedy_length (step : Picks → Fin 3) (t : Nat) : (greedy step t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [greedy,ih]

theorem viable_child (len : ∀ xs, good xs → xs.length = m)
    {xs : Picks} (v : Viable good xs) (short : xs.length < m) :
    ∃ a, Viable good (xs ++ [a]) := by
  obtain ⟨tail,h⟩ := v
  cases tail with
  | nil =>
    have e := len _ h
    rw [List.append_nil] at e
    omega
  | cons a l => exact ⟨a,l,by simpa using h⟩

theorem greedy_viable (h : Preserves good m step) (yes : ∃ xs, good xs)
    {t : Nat} (bound : t ≤ m) : Viable good (greedy step t) := by
  induction t with
  | zero =>
    obtain ⟨xs,hx⟩ := yes
    exact ⟨xs,hx⟩
  | succ t ih =>
    exact h _ (ih (by omega)) (by rw [greedy_length]; omega)

theorem greedy_good (len : ∀ xs, good xs → xs.length = m) (h : Preserves good m step)
    (yes : ∃ xs, good xs) : good (greedy step m) := by
  obtain ⟨tail,hx⟩ := greedy_viable h yes (Nat.le_refl m)
  have e := len _ hx
  rw [List.length_append,greedy_length] at e
  have empty := List.length_eq_zero_iff.mp (show tail.length = 0 by omega)
  rwa [empty,List.append_nil] at hx

theorem greedy_iff (len : ∀ xs, good xs → xs.length = m) (h : Preserves good m step) :
    (∃ xs, good xs) ↔ good (greedy step m) :=
  ⟨greedy_good len h,fun hit => ⟨_,hit⟩⟩

def planPick (xs : Picks) (i : Fin m) : Fin 3 := xs[i.val]?.getD 0

def GoodPlan (F : LitForm I m) (xs : Picks) : Prop :=
  xs.length = m ∧ ∀ i j, ¬ conflict F (i,planPick xs i) (j,planPick xs j)

instance goodPlanDecidable [DecidableEq I] (F : LitForm I m) (xs : Picks) :
    Decidable (GoodPlan F xs) := by unfold GoodPlan; infer_instance

theorem planPick_ofFn (pick : Fin m → Fin 3) (i : Fin m) :
    planPick (List.ofFn pick) i = pick i := by
  simp [planPick,List.getElem?_ofFn,i.isLt]

theorem sat_plan (F : LitForm I m) : Sat F ↔ ∃ xs, GoodPlan F xs := by
  rw [sat_iff_choices]
  constructor
  · rintro ⟨pick,ok⟩
    refine ⟨List.ofFn pick,List.length_ofFn,?_⟩
    intro i j
    rw [planPick_ofFn,planPick_ofFn]
    exact ok i j
  · rintro ⟨xs,_,ok⟩
    exact ⟨planPick xs,ok⟩

theorem sat_greedy (F : LitForm I m) (h : Preserves (GoodPlan F) m step) :
    Sat F ↔ GoodPlan F (greedy step m) :=
  (sat_plan F).trans (greedy_iff (fun _ e => e.1) h)

def greedyCheck [DecidableEq I] (F : LitForm I m) (step : Picks → Fin 3) : Bool :=
  decide (GoodPlan F (greedy step m))

theorem greedyCheck_iff [DecidableEq I] (F : LitForm I m)
    (h : Preserves (GoodPlan F) m step) :
    greedyCheck F step = true ↔ Sat F := by
  rw [greedyCheck,decide_eq_true_eq,←sat_greedy F h]

theorem greedyCheck_unsat [DecidableEq I] (F : LitForm I m) (no : ¬ Sat F)
    (step : Picks → Fin 3) : greedyCheck F step = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact no ((sat_plan F).mpr ⟨greedy step m,of_decide_eq_true h⟩)

/-- Set a variable to true exactly when it occurs positively in a
selected slot. Unmentioned variables default to false. -/
def planAssignment [DecidableEq I] (F : LitForm I m) (xs : Picks) (a : I) : Bool :=
  (List.ofFn (fun j : Fin m => j)).any (fun j =>
    decide ((F j (planPick xs j)).1 = a ∧ (F j (planPick xs j)).2 = true))

theorem planAssignment_iff [DecidableEq I] (F : LitForm I m) (xs : Picks) (a : I) :
    planAssignment F xs a = true ↔
      ∃ j, (F j (planPick xs j)).1 = a ∧ (F j (planPick xs j)).2 = true := by
  simp [planAssignment,List.any_eq_true,List.mem_ofFn]

theorem planAssignment_sound [DecidableEq I] (F : LitForm I m) {xs : Picks}
    (ok : GoodPlan F xs) (i : Fin m) :
    planAssignment F xs (F i (planPick xs i)).1 = (F i (planPick xs i)).2 := by
  by_cases yes : (F i (planPick xs i)).2 = true
  · exact ((planAssignment_iff F xs _).mpr ⟨i,rfl,yes⟩).trans yes.symm
  · have no : planAssignment F xs (F i (planPick xs i)).1 ≠ true := by
      intro h
      obtain ⟨j,e,t⟩ := (planAssignment_iff F xs _).mp h
      have diff : (F i (planPick xs i)).2 ≠ (F j (planPick xs j)).2 :=
        fun u => yes (u.trans t)
      apply ok.2 i j
      refine ⟨?_,.inr ⟨e.symm,diff⟩⟩
      intro same
      exact diff (congrArg (fun s : Slot m => (F s.1 s.2).2) same)
    exact (Bool.eq_false_iff.mpr no).trans (Bool.eq_false_iff.mpr yes).symm

theorem greedy_witness [DecidableEq I] (F : LitForm I m)
    (h : Preserves (GoodPlan F) m step) (sat : Sat F) :
    ∀ i, ∃ j, planAssignment F (greedy step m) (F i j).1 = (F i j).2 :=
  fun i => ⟨_,planAssignment_sound F ((sat_greedy F h).mp sat) i⟩

end Joint.Exec
