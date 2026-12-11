import HallCubes

/-!
# Sound accumulation and finite progress of learned Hall clauses

The semantic candidate set below is used to state coverage and progress.  It
does not specify that an implementation materializes the powerset.  Checking
new source certificates preserves every source model, while a currently false
clause strictly shrinks that finite set.  The displayed bound is exponential;
there is no assumed polynomial bound on learning or refutation length.
-/

namespace CompatibilityPush.HallLearning

open PvsNP.CNF UniversalPush UniversalPush.TransversalBlocking
open CompatibilityPush.ClusterMatching CompatibilityPush.ConditionedMatching
open CompatibilityPush.SymbolicMatching CompatibilityPush.HallCubes

variable {n b : Nat}

abbrev ClauseData (n b : Nat) := Finset (Fin b) × Finset (Fin n) × Finset (Fin n)

def checkLearned (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) (learned : List (ClauseData n b)) : Bool :=
  learned.all (fun c => checkCube blocks edges deleted label c.1 c.2.1 c.2.2)

def learnedValue (blocks : Fin b → List (Fin n)) (deleted : Finset (Fin n))
    (learned : List (ClauseData n b)) (selected : Finset (Fin n)) : Bool :=
  learned.all (fun c => clauseValue (demandPins blocks deleted c.1) c.2.2 selected)

theorem checkLearned_exact (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) (learned : List (ClauseData n b)) :
    checkLearned blocks edges deleted label learned = true ↔
      ∀ c ∈ learned, CubeCertificate blocks edges deleted label c.1 c.2.1 c.2.2 := by
  simp only [checkLearned, List.all_eq_true, checkCube_exact]

theorem learnedValue_snoc (blocks : Fin b → List (Fin n)) (deleted : Finset (Fin n))
    (learned : List (ClauseData n b)) (c : ClauseData n b) (selected : Finset (Fin n)) :
    learnedValue blocks deleted (learned ++ [c]) selected =
      (learnedValue blocks deleted learned selected &&
        clauseValue (demandPins blocks deleted c.1) c.2.2 selected) := by
  simp [learnedValue]

theorem matching_satisfies_checked_learning (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (learned : List (ClauseData n b))
    (hcheck : checkLearned blocks edges deleted label learned = true)
    (hm : NetworkMatchingAt (compile blocks edges deleted label) selected) :
    learnedValue blocks deleted learned selected = true := by
  apply List.all_eq_true.mpr
  intro c hc
  exact matching_satisfies_cube_clause blocks edges deleted selected label ht c.1 c.2.1 c.2.2
    ((checkLearned_exact blocks edges deleted label learned).mp hcheck c hc) hm

theorem learning_preserves_pinned_goal_models (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (ho : Owners blocks)
    (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (learned : List (ClauseData n b)) (hcheck : checkLearned blocks edges deleted label learned = true)
    (goal : (Fin n → Bool) → Prop) (w : Fin n → Bool) :
    (Sat w (source blocks edges) ∧ Pins deleted selected w ∧ goal w) ↔
      Sat w (source blocks edges) ∧ Pins deleted selected w ∧ goal w ∧
        learnedValue blocks deleted learned selected = true := by
  constructor
  · rintro ⟨hw, hp, hg⟩
    have hm := (conditioned_symbolic_exact blocks edges deleted selected label ht ho hl hc).mp
      ⟨w, hw, hp⟩
    exact ⟨hw, hp, hg, matching_satisfies_checked_learning blocks edges deleted selected label ht
      learned hcheck ((matching_iff_network blocks edges deleted selected label ht).mp hm.2)⟩
  · exact fun h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- A semantic set for proving coverage.  A search implementation need not
construct this finite set explicitly. -/
def candidates (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) (learned : List (ClauseData n b)) :
    Finset (Finset (Fin n)) :=
  deleted.powerset.filter (fun selected =>
    safeValue (compile blocks edges deleted label) selected && learnedValue blocks deleted learned selected)

theorem mem_candidates (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) (learned : List (ClauseData n b))
    (selected : Finset (Fin n)) :
    selected ∈ candidates blocks edges deleted label learned ↔
      selected ⊆ deleted ∧ safeValue (compile blocks edges deleted label) selected = true ∧
        learnedValue blocks deleted learned selected = true := by
  simp [candidates]

theorem candidates_snoc_subset (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n)) (label : Fin n → Fin n)
    (learned : List (ClauseData n b)) (c : ClauseData n b) :
    candidates blocks edges deleted label (learned ++ [c]) ⊆
      candidates blocks edges deleted label learned := by
  intro selected hs
  obtain ⟨ht, hsafe, hv⟩ := (mem_candidates blocks edges deleted label (learned ++ [c]) selected).mp hs
  rw [learnedValue_snoc, Bool.and_eq_true] at hv
  exact (mem_candidates blocks edges deleted label learned selected).mpr ⟨ht, hsafe, hv.1⟩

theorem falsified_clause_removes_current (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n)) (label : Fin n → Fin n)
    (learned : List (ClauseData n b)) (c : ClauseData n b) (selected : Finset (Fin n))
    (hf : clauseValue (demandPins blocks deleted c.1) c.2.2 selected = false) :
    selected ∉ candidates blocks edges deleted label (learned ++ [c]) := by
  intro hs
  have hv := ((mem_candidates blocks edges deleted label (learned ++ [c]) selected).mp hs).2.2
  rw [learnedValue_snoc, hf, Bool.and_false] at hv
  cases hv

theorem learned_clause_strict_progress (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n)) (label : Fin n → Fin n)
    (learned : List (ClauseData n b)) (c : ClauseData n b) (selected : Finset (Fin n))
    (hs : selected ∈ candidates blocks edges deleted label learned)
    (hf : clauseValue (demandPins blocks deleted c.1) c.2.2 selected = false) :
    (candidates blocks edges deleted label (learned ++ [c])).card <
      (candidates blocks edges deleted label learned).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨candidates_snoc_subset blocks edges deleted label learned c, ?_⟩
  intro heq
  apply falsified_clause_removes_current blocks edges deleted label learned c selected hf
  rw [heq]
  exact hs

theorem candidate_count_bound (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n)) (label : Fin n → Fin n)
    (learned : List (ClauseData n b)) :
    (candidates blocks edges deleted label learned).card ≤ 2 ^ deleted.card := by
  have h := Finset.card_le_card (Finset.filter_subset
    (fun selected => safeValue (compile blocks edges deleted label) selected &&
      learnedValue blocks deleted learned selected) deleted.powerset)
  simpa only [candidates, Finset.card_powerset] using h

theorem checked_empty_candidate_set_refutes_source (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n)) (label : Fin n → Fin n)
    (ho : Owners blocks) (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (learned : List (ClauseData n b))
    (hcheck : checkLearned blocks edges deleted label learned = true)
    (hempty : candidates blocks edges deleted label learned = ∅) :
    ¬ Satisfiable (source blocks edges) := by
  intro hs
  obtain ⟨selected, ht, hsafe, hm⟩ :=
    (source_iff_conditional_network blocks edges deleted label ho hl hc).mp hs
  have hv := matching_satisfies_checked_learning blocks edges deleted selected label ht learned hcheck hm
  have hmem := (mem_candidates blocks edges deleted label learned selected).mpr ⟨ht, hsafe, hv⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

end CompatibilityPush.HallLearning
