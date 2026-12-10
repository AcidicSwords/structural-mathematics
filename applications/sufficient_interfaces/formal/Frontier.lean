import SatGraph
import Prune

/-!
SAT by retaining representatives of future-compatible choices. A branch
can be dropped whenever another actual branch permits every remaining
literal it permitted. The same surviving future choices can then be used.
-/
namespace Joint.Exec
abbrev Partial (m : Nat) := List (Slot m)
variable {I : Type} {m : Nat}

def Fits (F : LitForm I m) (p : Partial m) (s : Slot m) :=
  ∀ a ∈ p, ¬ conflict F a s

def Dominates (F : LitForm I m) (todo : List (Fin m)) (p q : Partial m) :=
  ∀ i ∈ todo, ∀ b : Fin 3, Fits F q (i,b) → Fits F p (i,b)

def Future (F : LitForm I m) (todo : List (Fin m)) (p : Partial m) :=
  ∃ pick : Fin m → Fin 3, (∀ i ∈ todo, Fits F p (i,pick i)) ∧
    (∀ i ∈ todo, ∀ j ∈ todo, ¬ conflict F (i,pick i) (j,pick j))

def History (F : LitForm I m) (todo : List (Fin m)) (p : Partial m) :=
  (∀ s ∈ p, Fits F p s) ∧ ∀ i, i ∉ todo → ∃ b, (i,b) ∈ p

instance fitsDecision [DecidableEq I] (F : LitForm I m) (p : Partial m) (s : Slot m) :
    Decidable (Fits F p s) := by unfold Fits; infer_instance

instance dominatesDecision [DecidableEq I] (F : LitForm I m)
    (todo : List (Fin m)) (p q : Partial m) :
    Decidable (Dominates F todo p q) := by unfold Dominates; infer_instance

theorem future_dom {F : LitForm I m} {todo : List (Fin m)} {p q : Partial m}
    (d : Dominates F todo p q) (v : Future F todo q) : Future F todo p := by
  obtain ⟨pick,ok,c⟩ := v
  exact ⟨pick,fun i h => d i h _ (ok i h),c⟩

theorem history_sat {F : LitForm I m} {p : Partial m} (h : History F [] p) : Sat F := by
  have all (i : Fin m) := h.2 i (by simp)
  let pick := fun i => Classical.choose (all i)
  have mem (i : Fin m) : (i,pick i) ∈ p := Classical.choose_spec (all i)
  exact (sat_iff_choices F).mpr ⟨pick,fun i j => h.1 _ (mem j) _ (mem i)⟩

theorem history_step {F : LitForm I m} {p : Partial m} {todo : List (Fin m)}
    {i : Fin m} {a : Fin 3} (h : History F (i::todo) p) (ok : Fits F p (i,a)) :
    History F todo ((i,a)::p) := by
  constructor
  · intro s hs t ht
    rcases List.mem_cons.mp hs with rfl | old <;> rcases List.mem_cons.mp ht with rfl | other
    · exact conflict_irrel _ _
    · exact ok _ other
    · exact fun bad => ok _ old (conflict_symm _ bad)
    · exact h.1 _ old _ other
  · intro j hj
    by_cases e : j = i
    · subst j
      exact ⟨a,by simp⟩
    obtain ⟨b,hb⟩ := h.2 j (by simp [hj,e])
    exact ⟨b,List.mem_cons_of_mem _ hb⟩

theorem future_step {F : LitForm I m} {p : Partial m} {todo : List (Fin m)}
    {i : Fin m} (v : Future F (i::todo) p) :
    ∃ a, Fits F p (i,a) ∧ Future F todo ((i,a)::p) := by
  obtain ⟨pick,ok,c⟩ := v
  refine ⟨pick i,ok i List.mem_cons_self,pick,?_,?_⟩
  · intro j hj s hs
    rcases List.mem_cons.mp hs with rfl | old
    · exact c _ List.mem_cons_self _ (List.mem_cons_of_mem _ hj)
    · exact ok _ (List.mem_cons_of_mem _ hj) _ old
  · exact fun j hj k hk => c j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk)

variable [DecidableEq I]

def advance (F : LitForm I m) (i : Fin m) (ps : List (Partial m)) : List (Partial m) :=
  ps.flatMap fun p => (([0,1,2] : List (Fin 3)).filter
    (fun a => decide (Fits F p (i,a)))).map (fun a => (i,a)::p)

theorem advance_mem (F : LitForm I m) (i : Fin m) (ps : List (Partial m)) (q : Partial m) :
    q ∈ advance F i ps ↔ ∃ p ∈ ps, ∃ a, Fits F p (i,a) ∧ (i,a)::p = q := by
  have all : ∀ a : Fin 3, a ∈ ([0,1,2] : List (Fin 3)) := by decide
  simp only [advance,List.mem_flatMap,List.mem_map,List.mem_filter,all,true_and,decide_eq_true_eq]

def domBit (F : LitForm I m) (todo : List (Fin m)) (p q : Partial m) : Bool :=
  decide (Dominates F todo p q)

def frontierStep (F : LitForm I m) (i : Fin m) (todo : List (Fin m)) (ps : List (Partial m)) :=
  prune (domBit F todo) (advance F i ps)

def frontier (F : LitForm I m) : List (Fin m) → List (Partial m) → List (Partial m)
  | [], ps => ps
  | i::todo, ps => frontier F todo (frontierStep F i todo ps)

def frontierSolve (F : LitForm I m) : Option (Partial m) :=
  (frontier F (List.ofFn (fun j : Fin m => j)) [[]]).head?

theorem frontier_antichain (F : LitForm I m) (i : Fin m) (todo : List (Fin m))
    (ps : List (Partial m)) :
    (frontierStep F i todo ps).Pairwise
      (fun p q => ¬ Dominates F todo p q ∧ ¬ Dominates F todo q p) := by
  simpa only [frontierStep,domBit,decide_eq_false_iff_not] using
    prune_antichain (domBit F todo) (advance F i ps)

theorem frontier_sound (F : LitForm I m) (todo : List (Fin m)) (ps : List (Partial m))
    (h : ∀ p ∈ ps, History F todo p) :
    ∀ q ∈ frontier F todo ps, History F [] q := by
  induction todo generalizing ps with
  | nil => exact h
  | cons i todo ih =>
    apply ih
    intro q hq
    have mem := prune_mem (domBit F todo) hq
    obtain ⟨p,hp,a,ok,rfl⟩ := (advance_mem F i ps q).mp mem
    exact history_step (h _ hp) ok

theorem frontier_complete (F : LitForm I m) (todo : List (Fin m)) (ps : List (Partial m))
    (v : ∃ p ∈ ps, Future F todo p) :
    ∃ q ∈ frontier F todo ps, Future F [] q := by
  induction todo generalizing ps with
  | nil => exact v
  | cons i todo ih =>
    apply ih
    obtain ⟨p,hp,v⟩ := v
    obtain ⟨a,ok,next⟩ := future_step v
    have mem := (advance_mem F i ps _).mpr ⟨p,hp,a,ok,rfl⟩
    have refl (x) : domBit F todo x x = true :=
      decide_eq_true (show Dominates F todo x x from fun _ _ _ h => h)
    have trans (x y z) (a : domBit F todo x y = true) (b : domBit F todo y z = true) :
        domBit F todo x z = true := by
      have d : Dominates F todo x y := of_decide_eq_true a
      have e : Dominates F todo y z := of_decide_eq_true b
      exact decide_eq_true (show Dominates F todo x z from fun j hj k h => d j hj k (e j hj k h))
    obtain ⟨q,hq,d⟩ := prune_dominates refl trans mem
    exact ⟨q,hq,future_dom (of_decide_eq_true d) next⟩

theorem frontier_witness (F : LitForm I m) {p : Partial m} (h : frontierSolve F = some p) :
    History F [] p := by
  apply frontier_sound F (List.ofFn (fun j : Fin m => j)) [[]] _ p
  · exact List.mem_of_mem_head? h
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨by simp,fun i hi => False.elim (hi (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩

theorem frontier_sat (F : LitForm I m) : (frontierSolve F).isSome = true ↔ Sat F := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
    exact history_sat (frontier_witness F hp)
  · intro sat
    obtain ⟨pick,c⟩ := (sat_iff_choices F).mp sat
    obtain ⟨q,hq,_⟩ := frontier_complete F (List.ofFn (fun j : Fin m => j)) [[]]
      ⟨[],by simp,pick,by simp [Fits],fun i _ j _ => c i j⟩
    unfold frontierSolve
    cases e : frontier F (List.ofFn (fun j : Fin m => j)) [[]] with
    | nil => rw [e] at hq; contradiction
    | cons _ _ => rfl

def partialAssignment (F : LitForm I m) (p : Partial m) (x : I) : Bool :=
  p.any (fun a => decide ((F a.1 a.2).1 = x ∧ (F a.1 a.2).2 = true))

def frontierAssignment (F : LitForm I m) : Option (Vec I) :=
  (frontierSolve F).map (partialAssignment F)

theorem partial_selected (F : LitForm I m) {p : Partial m} (h : History F [] p)
    (s : Slot m) (hs : s ∈ p) :
    partialAssignment F p (F s.1 s.2).1 = (F s.1 s.2).2 := by
  by_cases yes : (F s.1 s.2).2 = true
  · rw [yes]
    exact List.any_eq_true.mpr ⟨s,hs,decide_eq_true (And.intro rfl yes)⟩
  · rw [Bool.eq_false_iff.mpr yes]
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp bad
    have ok : (F a.1 a.2).1 = (F s.1 s.2).1 ∧ (F a.1 a.2).2 = true := of_decide_eq_true hit
    have diff : (F a.1 a.2).2 ≠ (F s.1 s.2).2 := fun e => yes (e.symm.trans ok.2)
    apply h.1 _ hs _ ha
    exact ⟨fun e => diff (congrArg (fun u : Slot m => (F u.1 u.2).2) e),.inr ⟨ok.1,diff⟩⟩

theorem frontier_assignment_sound (F : LitForm I m) {x : Vec I}
    (h : frontierAssignment F = some x) : ∀ i, ∃ j, x (F i j).1 = (F i j).2 := by
  unfold frontierAssignment at h
  cases e : frontierSolve F with
  | none => rw [e] at h; contradiction
  | some p =>
    rw [e] at h
    have eq : partialAssignment F p = x := Option.some.inj h
    rw [←eq]
    have hp := frontier_witness F e
    intro i
    obtain ⟨j,hj⟩ := hp.2 i (by simp)
    exact ⟨j,partial_selected F hp _ hj⟩

theorem frontier_assignment_sat (F : LitForm I m) :
    (frontierAssignment F).isSome = true ↔ Sat F := by
  rw [←frontier_sat F]
  unfold frontierAssignment
  cases frontierSolve F <;> rfl

end Joint.Exec
