import ClusterHall

/-!
# Exact conditioning before matching acquisition

Deleted vertices D are pinned: precisely T ⊆ D are true.  Satisfied blocks are
removed; demanded blocks retain only unpinned vertices not adjacent to T.  Only
vertices in demanded blocks remain active.  The lift turns all inactive,
unpinned vertices off.  This is an existence/witness theorem, not a count
bijection.  Actual successful residual acquisition is required for the matching
corollary; arbitrary graphs are not assumed to be clique unions.
-/

namespace CompatibilityPush.ConditionedMatching

open PvsNP.CNF UniversalPush.TransversalBlocking
open CompatibilityPush.ClusterMatching

variable {n b : Nat}

def Pins (deleted selected : Finset (Fin n)) (w : Fin n → Bool) : Prop :=
  ∀ v ∈ deleted, w v = decide (v ∈ selected)

def SafePins (edges : List (Fin n × Fin n)) (selected : Finset (Fin n)) : Prop :=
  ∀ e ∈ edges, ¬ (e.1 ∈ selected ∧ e.2 ∈ selected)

def Demanded (blocks : Fin b → List (Fin n)) (selected : Finset (Fin n)) (i : Fin b) : Prop :=
  ¬ ∃ v ∈ blocks i, v ∈ selected

instance (blocks : Fin b → List (Fin n)) (selected : Finset (Fin n)) (i : Fin b) :
    Decidable (Demanded blocks selected i) :=
  inferInstanceAs (Decidable (¬ ∃ v ∈ blocks i, v ∈ selected))

def Available (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (v : Fin n) : Prop :=
  v ∉ deleted ∧ ∀ u ∈ selected, ¬ Adjacent edges u v

instance (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n)) (v : Fin n) :
    Decidable (Available edges deleted selected v) :=
  inferInstanceAs (Decidable (v ∉ deleted ∧ ∀ u ∈ selected, ¬ Adjacent edges u v))

def Active (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (v : Fin n) : Prop :=
  Available edges deleted selected v ∧ ∃ i, Demanded blocks selected i ∧ v ∈ blocks i

instance (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (v : Fin n) :
    Decidable (Active blocks edges deleted selected v) :=
  inferInstanceAs (Decidable (Available edges deleted selected v ∧
    ∃ i, Demanded blocks selected i ∧ v ∈ blocks i))

def residualBlocks (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) : List (List (Fin n)) :=
  ((List.finRange b).filter (fun i => decide (Demanded blocks selected i))).map
    (fun i => (blocks i).filter (fun v => decide (Active blocks edges deleted selected v)))

def residualEdges (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) : List (Fin n × Fin n) :=
  edges.filter (fun e => decide (Active blocks edges deleted selected e.1 ∧
    Active blocks edges deleted selected e.2))

def residualParsed (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) : Parsed n :=
  ⟨residualBlocks blocks edges deleted selected, residualEdges blocks edges deleted selected⟩

def residualSource (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) : Formula (Fin n) :=
  formula (residualBlocks blocks edges deleted selected) (residualEdges blocks edges deleted selected)

theorem residualSource_eq_source (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n)) :
    residualSource blocks edges deleted selected =
      source (residualParsed blocks edges deleted selected).blockFn
        (residualParsed blocks edges deleted selected).edges := by
  rw [source, Parsed.blockFn_list]
  rfl

theorem formula_semantics (blocks : List (List (Fin n)))
    (edges : List (Fin n × Fin n)) (w : Fin n → Bool) :
    Sat w (formula blocks edges) ↔
      (∀ block ∈ blocks, ∃ v ∈ block, w v = true) ∧
      (∀ e ∈ edges, ¬ (w e.1 = true ∧ w e.2 = true)) := by
  simp only [formula, choices, exclusions, sat_append, sat_map,
    positive_sat_iff, edge_sat_iff]

theorem source_semantics (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (w : Fin n → Bool) :
    Sat w (source blocks edges) ↔
      (∀ i, ∃ v ∈ blocks i, w v = true) ∧
      (∀ e ∈ edges, ¬ (w e.1 = true ∧ w e.2 = true)) := by
  rw [source, formula_semantics]
  simp

theorem residual_semantics (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n)) (w : Fin n → Bool) :
    Sat w (residualSource blocks edges deleted selected) ↔
      (∀ i, Demanded blocks selected i →
        ∃ v ∈ blocks i, Active blocks edges deleted selected v ∧ w v = true) ∧
      (∀ e ∈ edges, Active blocks edges deleted selected e.1 →
        Active blocks edges deleted selected e.2 → ¬ (w e.1 = true ∧ w e.2 = true)) := by
  rw [residualSource, formula_semantics]
  simp only [residualBlocks, residualEdges, List.forall_mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨hb, he⟩
    constructor
    · intro i hi
      obtain ⟨v, hv, ht⟩ := hb i hi
      exact ⟨v, hv.1, hv.2, ht⟩
    · intro e he' ha hb'
      exact he e ⟨he', ha, hb'⟩
  · rintro ⟨hb, he⟩
    constructor
    · intro i hi
      obtain ⟨v, hv, ha, ht⟩ := hb i hi
      exact ⟨v, ⟨hv, ha⟩, ht⟩
    · intro e he'
      exact he e he'.1 he'.2.1 he'.2.2

theorem pinned_true {deleted selected : Finset (Fin n)} {w : Fin n → Bool}
    (ht : selected ⊆ deleted) (hp : Pins deleted selected w) {v : Fin n}
    (hv : v ∈ selected) : w v = true := by
  rw [hp v (ht hv)]
  simp [hv]

theorem model_safe_pins (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (ht : selected ⊆ deleted) (w : Fin n → Bool)
    (hw : Sat w (source blocks edges)) (hp : Pins deleted selected w) :
    SafePins edges selected := by
  intro e he hboth
  exact ((source_semantics blocks edges w).mp hw).2 e he
    ⟨pinned_true ht hp hboth.1, pinned_true ht hp hboth.2⟩

theorem demanded_true_active (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (ht : selected ⊆ deleted) (w : Fin n → Bool)
    (hw : Sat w (source blocks edges)) (hp : Pins deleted selected w)
    (i : Fin b) (hi : Demanded blocks selected i) (v : Fin n)
    (hv : v ∈ blocks i) (htrue : w v = true) : Active blocks edges deleted selected v := by
  refine ⟨⟨?_, ?_⟩, i, hi, hv⟩
  · intro hd
    have hsel : v ∈ selected := by
      have heq := hp v hd
      rw [htrue] at heq
      exact of_decide_eq_true heq.symm
    exact hi ⟨v, hv, hsel⟩
  · intro u hu hadj
    exact adjacent_not_both blocks edges w hw u v hadj ⟨pinned_true ht hp hu, htrue⟩

theorem model_restricts_to_residual (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (ht : selected ⊆ deleted) (w : Fin n → Bool)
    (hw : Sat w (source blocks edges)) (hp : Pins deleted selected w) :
    Sat w (residualSource blocks edges deleted selected) := by
  apply (residual_semantics blocks edges deleted selected w).mpr
  constructor
  · intro i hi
    obtain ⟨v, hv, htrue⟩ := source_block_true blocks edges w hw i
    exact ⟨v, hv, demanded_true_active blocks edges deleted selected ht w hw hp i hi v hv htrue,
      htrue⟩
  · intro e he _ _
    exact ((source_semantics blocks edges w).mp hw).2 e he

def lift (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (w : Fin n → Bool) : Fin n → Bool :=
  fun v => if v ∈ selected then true
    else if Active blocks edges deleted selected v then w v else false

theorem lift_true_iff (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (w : Fin n → Bool) (v : Fin n) :
    lift blocks edges deleted selected w v = true ↔
      v ∈ selected ∨ (Active blocks edges deleted selected v ∧ w v = true) := by
  by_cases hs : v ∈ selected
  · simp [lift, hs]
  · by_cases ha : Active blocks edges deleted selected v <;> simp [lift, hs, ha]

theorem lift_respects_pins (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n)) (w : Fin n → Bool) :
    Pins deleted selected (lift blocks edges deleted selected w) := by
  intro v hv
  have ha : ¬ Active blocks edges deleted selected v := fun h => h.1.1 hv
  by_cases hs : v ∈ selected <;> simp [lift, hs, ha]

theorem residual_lifts_to_model (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (hsafe : SafePins edges selected) (w : Fin n → Bool)
    (hw : Sat w (residualSource blocks edges deleted selected)) :
    Sat (lift blocks edges deleted selected w) (source blocks edges) := by
  have hr := (residual_semantics blocks edges deleted selected w).mp hw
  apply (source_semantics blocks edges _).mpr
  constructor
  · intro i
    by_cases hd : Demanded blocks selected i
    · obtain ⟨v, hv, ha, htrue⟩ := hr.1 i hd
      exact ⟨v, hv, (lift_true_iff blocks edges deleted selected w v).mpr (Or.inr ⟨ha, htrue⟩)⟩
    · have he : ∃ v ∈ blocks i, v ∈ selected := Classical.not_not.mp hd
      obtain ⟨v, hv, hsel⟩ := he
      exact ⟨v, hv, (lift_true_iff blocks edges deleted selected w v).mpr (Or.inl hsel)⟩
  · intro e he hboth
    have ha := (lift_true_iff blocks edges deleted selected w e.1).mp hboth.1
    have hb := (lift_true_iff blocks edges deleted selected w e.2).mp hboth.2
    rcases ha with hsa | ⟨haa, hwa⟩
    · rcases hb with hsb | ⟨hab, _⟩
      · exact hsafe e he ⟨hsa, hsb⟩
      · exact hab.1.2 e.1 hsa (Or.inl he)
    · rcases hb with hsb | ⟨hab, hwb⟩
      · exact haa.1.2 e.2 hsb (Or.inr he)
      · exact hr.2 e he haa hab ⟨hwa, hwb⟩

theorem conditioned_source_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (ht : selected ⊆ deleted) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted selected w) ↔
      SafePins edges selected ∧ Satisfiable (residualSource blocks edges deleted selected) := by
  constructor
  · rintro ⟨w, hw, hp⟩
    exact ⟨model_safe_pins blocks edges deleted selected ht w hw hp,
      w, model_restricts_to_residual blocks edges deleted selected ht w hw hp⟩
  · rintro ⟨hsafe, w, hw⟩
    exact ⟨lift blocks edges deleted selected w,
      residual_lifts_to_model blocks edges deleted selected hsafe w hw,
      lift_respects_pins blocks edges deleted selected w⟩

theorem conditioned_source_iff_matching (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (ht : selected ⊆ deleted) (table : Vector (Fin n) n)
    (ha : acquire (residualParsed blocks edges deleted selected).blockFn
      (residualParsed blocks edges deleted selected).edges = some table) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted selected w) ↔
      SafePins edges selected ∧ ∃ pick,
        Selection (residualParsed blocks edges deleted selected).blockFn table.get pick := by
  rw [conditioned_source_exact blocks edges deleted selected ht,
    residualSource_eq_source blocks edges deleted selected]
  rw [acquired_satisfiable_iff _ _ table ha]

def selectedOf (deleted : Finset (Fin n)) (w : Fin n → Bool) : Finset (Fin n) :=
  deleted.filter (fun v => w v = true)

theorem selectedOf_subset (deleted : Finset (Fin n)) (w : Fin n → Bool) :
    selectedOf deleted w ⊆ deleted := Finset.filter_subset _ _

theorem selectedOf_pins (deleted : Finset (Fin n)) (w : Fin n → Bool) :
    Pins deleted (selectedOf deleted w) w := by
  intro v hv
  cases hw : w v <;> simp [selectedOf, hv, hw]

/-- Every original model appears in a branch.  The union is an existence cover;
the lift in each branch deliberately suppresses optional inactive selections. -/
theorem finite_conditioning_cover (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n)) :
    Satisfiable (source blocks edges) ↔
      ∃ selected ∈ deleted.powerset, SafePins edges selected ∧
        Satisfiable (residualSource blocks edges deleted selected) := by
  constructor
  · rintro ⟨w, hw⟩
    let selected := selectedOf deleted w
    have ht : selected ⊆ deleted := selectedOf_subset deleted w
    refine ⟨selected, Finset.mem_powerset.mpr ht, ?_⟩
    exact (conditioned_source_exact blocks edges deleted selected ht).mp
      ⟨w, hw, selectedOf_pins deleted w⟩
  · rintro ⟨selected, hsel, hs⟩
    obtain ⟨w, hw, _⟩ :=
      (conditioned_source_exact blocks edges deleted selected (Finset.mem_powerset.mp hsel)).mpr hs
    exact ⟨w, hw⟩

theorem conditioning_case_count (deleted : Finset (Fin n)) :
    deleted.powerset.card = 2 ^ deleted.card := Finset.card_powerset deleted

/-- Complete matching cover under the actual acquisition results for all branches.
No small-modulator or polynomial-branch-count hypothesis is silently supplied. -/
theorem finite_matching_cover (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n))
    (acquired : ∀ selected ∈ deleted.powerset, ∃ table,
      acquire (residualParsed blocks edges deleted selected).blockFn
        (residualParsed blocks edges deleted selected).edges = some table) :
    Satisfiable (source blocks edges) ↔
      ∃ selected ∈ deleted.powerset, SafePins edges selected ∧ ∃ table,
        acquire (residualParsed blocks edges deleted selected).blockFn
          (residualParsed blocks edges deleted selected).edges = some table ∧
        ∃ pick, Selection (residualParsed blocks edges deleted selected).blockFn table.get pick := by
  rw [finite_conditioning_cover blocks edges deleted]
  constructor
  · rintro ⟨selected, hmem, hsafe, hsat⟩
    obtain ⟨table, ha⟩ := acquired selected hmem
    refine ⟨selected, hmem, hsafe, table, ha, ?_⟩
    rw [residualSource_eq_source] at hsat
    exact (acquired_satisfiable_iff _ _ table ha).mp hsat
  · rintro ⟨selected, hmem, hsafe, table, ha, pick, hp⟩
    refine ⟨selected, hmem, hsafe, ?_⟩
    rw [residualSource_eq_source]
    exact (acquired_satisfiable_iff _ _ table ha).mpr ⟨pick, hp⟩

theorem covering_refutations_unsat (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n))
    (refuted : ∀ selected ∈ deleted.powerset,
      ¬ SafePins edges selected ∨ ¬ Satisfiable (residualSource blocks edges deleted selected)) :
    ¬ Satisfiable (source blocks edges) := by
  intro hsat
  obtain ⟨selected, hmem, hsafe, hres⟩ := (finite_conditioning_cover blocks edges deleted).mp hsat
  rcases refuted selected hmem with hbad | hbad
  · exact hbad hsafe
  · exact hbad hres

end CompatibilityPush.ConditionedMatching
