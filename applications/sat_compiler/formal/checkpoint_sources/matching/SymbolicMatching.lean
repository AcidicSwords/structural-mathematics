import ConditionedAcquisition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# One shared conditional matching interface

The interface stores demand input lists, one blocker list per vertex, fixed
block/resource incidence cells, and internal parameter conflicts.  It does not
materialize one residual source for every parameter assignment.  Its declared
storage is polynomial in the explicit finite carrier and source incidence size.
Existential readout of the parameters remains a separate operation.
-/

namespace CompatibilityPush.SymbolicMatching

open PvsNP.CNF UniversalPush UniversalPush.TransversalBlocking
open CompatibilityPush.ClusterMatching CompatibilityPush.ConditionedMatching
open scoped BigOperators

variable {n b : Nat}

structure Interface (n b : Nat) where
  deleted : Finset (Fin n)
  label : Vector (Fin n) n
  demands : Vector (List (Fin n)) b
  blockers : Vector (List (Fin n)) n
  cells : Vector (Vector (List (Fin n)) n) b
  conflicts : List (Fin n × Fin n)

def demandInputs (blocks : Fin b → List (Fin n)) (deleted : Finset (Fin n)) (i : Fin b) :=
  (blocks i).filter (fun v => decide (v ∈ deleted))

def blockerInputs (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n)) (v : Fin n) :=
  (List.finRange n).filter (fun u => decide (u ∈ deleted ∧ Adjacent edges u v))

def cellInputs (blocks : Fin b → List (Fin n)) (deleted : Finset (Fin n))
    (label : Fin n → Fin n) (i : Fin b) (j : Fin n) :=
  (blocks i).filter (fun v => decide (v ∉ deleted ∧ label v = j))

def conflictInputs (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n)) :=
  edges.filter (fun e => decide (e.1 ∈ deleted ∧ e.2 ∈ deleted))

def compile (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) : Interface n b :=
  ⟨deleted, Vector.ofFn label, Vector.ofFn (demandInputs blocks deleted),
    Vector.ofFn (blockerInputs edges deleted),
    Vector.ofFn (fun i => Vector.ofFn (cellInputs blocks deleted label i)),
    conflictInputs edges deleted⟩

def demandValue (q : Interface n b) (selected : Finset (Fin n)) (i : Fin b) : Bool :=
  (q.demands.get i).all (fun v => decide (v ∉ selected))

def availableValue (q : Interface n b) (selected : Finset (Fin n)) (v : Fin n) : Bool :=
  decide (v ∉ q.deleted) && (q.blockers.get v).all (fun u => decide (u ∉ selected))

def incidenceValue (q : Interface n b) (selected : Finset (Fin n)) (i : Fin b) (j : Fin n) : Bool :=
  ((q.cells.get i).get j).any (availableValue q selected)

def safeValue (q : Interface n b) (selected : Finset (Fin n)) : Bool :=
  q.conflicts.all (fun e => decide (¬ (e.1 ∈ selected ∧ e.2 ∈ selected)))

theorem compiled_label (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) (v : Fin n) :
    (compile blocks edges deleted label).label.get v = label v :=
  FiniteEqualityTable.vector_ofFn_get label v

theorem demandValue_exact (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (label : Fin n → Fin n)
    (ht : selected ⊆ deleted) (i : Fin b) :
    demandValue (compile blocks edges deleted label) selected i = true ↔ Demanded blocks selected i := by
  simp only [demandValue, compile, FiniteEqualityTable.vector_ofFn_get, demandInputs,
    List.all_eq_true, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    rintro ⟨v, hv, hsel⟩
    exact h v ⟨hv, ht hsel⟩ hsel
  · intro h v hv hsel
    exact h ⟨v, hv.1, hsel⟩

theorem availableValue_exact (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (label : Fin n → Fin n)
    (ht : selected ⊆ deleted) (v : Fin n) :
    availableValue (compile blocks edges deleted label) selected v = true ↔
      Available edges deleted selected v := by
  simp only [availableValue, compile, FiniteEqualityTable.vector_ofFn_get, blockerInputs,
    Bool.and_eq_true, List.all_eq_true, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hd, hb⟩
    refine ⟨of_decide_eq_true hd, ?_⟩
    intro u hu hadj
    exact hb u ⟨ht hu, hadj⟩ hu
  · rintro ⟨hd, hb⟩
    refine ⟨by simp [hd], ?_⟩
    intro u hu hsel
    exact hb u hsel hu.2

theorem cellInputs_exact (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) (i : Fin b) (j v : Fin n) :
    v ∈ (((compile blocks edges deleted label).cells.get i).get j) ↔
      v ∈ blocks i ∧ v ∉ deleted ∧ label v = j := by
  simp only [compile, FiniteEqualityTable.vector_ofFn_get, cellInputs, List.mem_filter,
    decide_eq_true_eq]

theorem incidenceValue_exact (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (label : Fin n → Fin n)
    (ht : selected ⊆ deleted) (i : Fin b) (j : Fin n) :
    incidenceValue (compile blocks edges deleted label) selected i j = true ↔
      ∃ v ∈ blocks i, label v = j ∧ Available edges deleted selected v := by
  simp only [incidenceValue, List.any_eq_true, cellInputs_exact,
    availableValue_exact blocks edges deleted selected label ht]
  constructor
  · rintro ⟨v, ⟨hv, _, hl⟩, ha⟩
    exact ⟨v, hv, hl, ha⟩
  · rintro ⟨v, hv, hl, ha⟩
    exact ⟨v, ⟨hv, ha.1, hl⟩, ha⟩

theorem safeValue_exact (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (label : Fin n → Fin n)
    (ht : selected ⊆ deleted) :
    safeValue (compile blocks edges deleted label) selected = true ↔ SafePins edges selected := by
  simp only [safeValue, compile, conflictInputs, List.all_eq_true, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · intro h e he hboth
    exact h e ⟨he, ht hboth.1, ht hboth.2⟩ hboth
  · intro h e he
    exact h e he.1

abbrev DemandIndex (q : Interface n b) (selected : Finset (Fin n)) :=
  {i : Fin b // demandValue q selected i = true}

def Candidate (q : Interface n b) (selected : Finset (Fin n)) (i : Fin b) (v : Fin n) : Prop :=
  v ∈ ((q.cells.get i).get (q.label.get v)) ∧ availableValue q selected v = true

def MatchingAt (q : Interface n b) (selected : Finset (Fin n)) : Prop :=
  ∃ pick : DemandIndex q selected → Fin n,
    (∀ i, Candidate q selected i.val (pick i)) ∧
    Function.Injective (fun i => q.label.get (pick i))

/-- A matching in the fixed conditional network, with optional demand rows. -/
def NetworkMatchingAt (q : Interface n b) (selected : Finset (Fin n)) : Prop :=
  ∃ route : DemandIndex q selected → Fin n, Function.Injective route ∧
    ∀ i, incidenceValue q selected i.val (route i) = true

theorem candidate_exact (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (label : Fin n → Fin n)
    (ht : selected ⊆ deleted) (i : Fin b) (v : Fin n) :
    Candidate (compile blocks edges deleted label) selected i v ↔
      v ∈ blocks i ∧ Available edges deleted selected v := by
  simp only [Candidate, compiled_label, cellInputs_exact,
    availableValue_exact blocks edges deleted selected label ht, and_true]
  constructor
  · rintro ⟨⟨hv, _⟩, ha⟩
    exact ⟨hv, ha⟩
  · rintro ⟨hv, ha⟩
    exact ⟨⟨hv, ha.1⟩, ha⟩

theorem matching_iff_network (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) :
    MatchingAt (compile blocks edges deleted label) selected ↔
      NetworkMatchingAt (compile blocks edges deleted label) selected := by
  classical
  constructor
  · rintro ⟨pick, hcan, hinj⟩
    refine ⟨fun i => (compile blocks edges deleted label).label.get (pick i), hinj, ?_⟩
    intro i
    exact List.any_eq_true.mpr ⟨pick i, (hcan i).1, (hcan i).2⟩
  · rintro ⟨route, hinj, havailable⟩
    have hex : ∀ i, ∃ v ∈ blocks i.val,
        label v = route i ∧ Available edges deleted selected v := by
      intro i
      exact (incidenceValue_exact blocks edges deleted selected label ht i.val (route i)).mp
        (havailable i)
    choose pick hblock hlabel hav using hex
    refine ⟨pick, ?_, ?_⟩
    · intro i
      exact (candidate_exact blocks edges deleted selected label ht i.val (pick i)).mpr
        ⟨hblock i, hav i⟩
    · intro i j heq
      have he : label (pick i) = label (pick j) := by simpa only [compiled_label] using heq
      exact hinj ((hlabel i).symm.trans (he.trans (hlabel j)))

theorem pinned_model_has_symbolic_matching (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (ho : Owners blocks)
    (hc : OutsidePartition edges deleted label) (w : Fin n → Bool)
    (hw : Sat w (source blocks edges)) (hp : Pins deleted selected w) :
    MatchingAt (compile blocks edges deleted label) selected := by
  classical
  let q := compile blocks edges deleted label
  have existsPick : ∀ i : DemandIndex q selected,
      ∃ v, Candidate q selected i.val v ∧ w v = true := by
    intro i
    obtain ⟨v, hv, htrue⟩ := source_block_true blocks edges w hw i.val
    have hd := (demandValue_exact blocks edges deleted selected label ht i.val).mp i.property
    have ha := demanded_true_active blocks edges deleted selected ht w hw hp i.val hd v hv htrue
    exact ⟨v, (candidate_exact blocks edges deleted selected label ht i.val v).mpr ⟨hv, ha.1⟩,
      htrue⟩
  choose pick hcan htrue using existsPick
  refine ⟨pick, hcan, ?_⟩
  intro i j heq
  have hi := (candidate_exact blocks edges deleted selected label ht i.val (pick i)).mp (hcan i)
  have hj := (candidate_exact blocks edges deleted selected label ht j.val (pick j)).mp (hcan j)
  by_cases hv : pick i = pick j
  · apply Subtype.ext
    exact ho i.val j.val (pick i) hi.1 (hv ▸ hj.1)
  · have hl : label (pick i) = label (pick j) := by
      simpa only [q, compiled_label] using heq
    have hadj := hc.2 (pick i) (pick j) hi.2.1 hj.2.1 hv hl
    exact False.elim (adjacent_not_both blocks edges w hw _ _ hadj ⟨htrue i, htrue j⟩)

theorem symbolic_matching_has_residual_model (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (hl : Loopless edges)
    (hc : OutsidePartition edges deleted label)
    (hm : MatchingAt (compile blocks edges deleted label) selected) :
    Satisfiable (residualSource blocks edges deleted selected) := by
  classical
  obtain ⟨pick, hcan, hinj⟩ := hm
  let q := compile blocks edges deleted label
  let w : Fin n → Bool := fun v => decide (∃ i : DemandIndex q selected, pick i = v)
  refine ⟨w, (residual_semantics blocks edges deleted selected w).mpr ?_⟩
  constructor
  · intro i hd
    let idx : DemandIndex q selected :=
      ⟨i, (demandValue_exact blocks edges deleted selected label ht i).mpr hd⟩
    have h := (candidate_exact blocks edges deleted selected label ht i (pick idx)).mp (hcan idx)
    refine ⟨pick idx, h.1, ⟨h.2, i, hd, h.1⟩, ?_⟩
    change decide (∃ k : DemandIndex q selected, pick k = pick idx) = true
    simp only [decide_eq_true_eq]
    exact ⟨idx, rfl⟩
  · intro e he ha hb hboth
    obtain ⟨i, hi⟩ := of_decide_eq_true hboth.1
    obtain ⟨j, hj⟩ := of_decide_eq_true hboth.2
    have heq : label (pick i) = label (pick j) := by
      rw [hi, hj]
      exact hc.1 e he ha.1.1 hb.1.1
    have hij : i = j := hinj (by simpa only [compiled_label] using heq)
    exact hl e he (hi.symm.trans (hij ▸ hj))

theorem conditioned_symbolic_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (ho : Owners blocks)
    (hl : Loopless edges) (hc : OutsidePartition edges deleted label) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted selected w) ↔
      safeValue (compile blocks edges deleted label) selected = true ∧
        MatchingAt (compile blocks edges deleted label) selected := by
  constructor
  · rintro ⟨w, hw, hp⟩
    exact ⟨(safeValue_exact blocks edges deleted selected label ht).mpr
      (model_safe_pins blocks edges deleted selected ht w hw hp),
      pinned_model_has_symbolic_matching blocks edges deleted selected label ht ho hc w hw hp⟩
  · rintro ⟨hs, hm⟩
    apply (conditioned_source_exact blocks edges deleted selected ht).mpr
    exact ⟨(safeValue_exact blocks edges deleted selected label ht).mp hs,
      symbolic_matching_has_residual_model blocks edges deleted selected label ht hl hc hm⟩

/-- One interface describes all parameter assignments; the existential readout
is present explicitly and has not been assigned a polynomial search bound. -/
theorem source_iff_symbolic_parameters (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n))
    (label : Fin n → Fin n) (ho : Owners blocks) (hl : Loopless edges)
    (hc : OutsidePartition edges deleted label) :
    Satisfiable (source blocks edges) ↔
      ∃ selected, selected ⊆ deleted ∧
        safeValue (compile blocks edges deleted label) selected = true ∧
        MatchingAt (compile blocks edges deleted label) selected := by
  constructor
  · rintro ⟨w, hw⟩
    let selected := selectedOf deleted w
    have ht : selected ⊆ deleted := selectedOf_subset deleted w
    exact ⟨selected, ht, (conditioned_symbolic_exact blocks edges deleted selected label ht ho hl hc).mp
      ⟨w, hw, selectedOf_pins deleted w⟩⟩
  · rintro ⟨selected, ht, hs, hm⟩
    obtain ⟨w, hw, _⟩ :=
      (conditioned_symbolic_exact blocks edges deleted selected label ht ho hl hc).mpr ⟨hs, hm⟩
    exact ⟨w, hw⟩

theorem source_iff_conditional_network (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n))
    (label : Fin n → Fin n) (ho : Owners blocks) (hl : Loopless edges)
    (hc : OutsidePartition edges deleted label) :
    Satisfiable (source blocks edges) ↔
      ∃ selected, selected ⊆ deleted ∧
        safeValue (compile blocks edges deleted label) selected = true ∧
        NetworkMatchingAt (compile blocks edges deleted label) selected := by
  rw [source_iff_symbolic_parameters blocks edges deleted label ho hl hc]
  constructor
  · rintro ⟨selected, ht, hs, hm⟩
    exact ⟨selected, ht, hs, (matching_iff_network blocks edges deleted selected label ht).mp hm⟩
  · rintro ⟨selected, ht, hs, hm⟩
    exact ⟨selected, ht, hs, (matching_iff_network blocks edges deleted selected label ht).mpr hm⟩

/-- Every disjoint-block, loopless source has a conditional matching interface.
Taking all variables as parameters is a coverage proof, not an efficient method
for the remaining existential parameter readout. -/
theorem universal_conditional_representation (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (ho : Owners blocks) (hl : Loopless edges) :
    Satisfiable (source blocks edges) ↔
      ∃ selected : Finset (Fin n),
        safeValue (compile blocks edges Finset.univ id) selected = true ∧
        NetworkMatchingAt (compile blocks edges Finset.univ id) selected := by
  have hc : OutsidePartition edges (Finset.univ : Finset (Fin n)) id := by
    constructor
    · intro e _ h
      exact False.elim (h (Finset.mem_univ _))
    · intro u v h
      exact False.elim (h (Finset.mem_univ _))
  rw [source_iff_conditional_network blocks edges Finset.univ id ho hl hc]
  simp only [Finset.subset_univ, true_and]

structure Evaluation (n b : Nat) where
  demands : Vector Bool b
  available : Vector Bool n
  incidences : Vector (Vector Bool n) b
  safe : Bool

/-- Availability is evaluated once per vertex and shared by all incidence cells. -/
def evaluate (q : Interface n b) (selected : Finset (Fin n)) : Evaluation n b :=
  let available := Vector.ofFn (availableValue q selected)
  ⟨Vector.ofFn (demandValue q selected), available,
    Vector.ofFn (fun i => Vector.ofFn (fun j => ((q.cells.get i).get j).any available.get)),
    safeValue q selected⟩

theorem evaluate_demands (q : Interface n b) (selected : Finset (Fin n)) (i : Fin b) :
    (evaluate q selected).demands.get i = demandValue q selected i :=
  FiniteEqualityTable.vector_ofFn_get _ _

theorem evaluate_available (q : Interface n b) (selected : Finset (Fin n)) (v : Fin n) :
    (evaluate q selected).available.get v = availableValue q selected v :=
  FiniteEqualityTable.vector_ofFn_get _ _

theorem evaluate_incidences (q : Interface n b) (selected : Finset (Fin n)) (i : Fin b) (j : Fin n) :
    ((evaluate q selected).incidences.get i).get j = incidenceValue q selected i j := by
  simp only [evaluate, FiniteEqualityTable.vector_ofFn_get, incidenceValue]
  have hfun : (Vector.ofFn (availableValue q selected)).get = availableValue q selected := by
    funext v
    exact FiniteEqualityTable.vector_ofFn_get _ _
  rw [hfun]

theorem evaluate_safe (q : Interface n b) (selected : Finset (Fin n)) :
    (evaluate q selected).safe = safeValue q selected := rfl

def literalCount (blocks : Fin b → List (Fin n)) : Nat := ∑ i, (blocks i).length

/-- A declared storage count: finite identifiers, family headers, and list
entries.  It is not a byte-machine or allocation-clock theorem. -/
def storageUnits (q : Interface n b) : Nat :=
  q.deleted.card + 2 * n + 2 * b + b * n +
    (∑ i, (q.demands.get i).length) + (∑ v, (q.blockers.get v).length) +
    (∑ i, ∑ j, ((q.cells.get i).get j).length) + q.conflicts.length

theorem demand_storage_bound (blocks : Fin b → List (Fin n)) (deleted : Finset (Fin n)) :
    (∑ i, (demandInputs blocks deleted i).length) ≤ literalCount blocks := by
  apply Finset.sum_le_sum
  intro i _
  exact List.length_filter_le _ _

theorem blocker_storage_bound (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n)) :
    (∑ v, (blockerInputs edges deleted v).length) ≤ n * n := by
  calc
    (∑ v, (blockerInputs edges deleted v).length) ≤ ∑ _v : Fin n, n := by
      apply Finset.sum_le_sum
      intro v _
      simpa only [blockerInputs, List.length_finRange] using
        (List.length_filter_le (fun u => decide (u ∈ deleted ∧ Adjacent edges u v)) (List.finRange n))
    _ = n * n := by simp

theorem cell_storage_bound (blocks : Fin b → List (Fin n)) (deleted : Finset (Fin n))
    (label : Fin n → Fin n) :
    (∑ i, ∑ j, (cellInputs blocks deleted label i j).length) ≤ n * literalCount blocks := by
  calc
    (∑ i, ∑ j, (cellInputs blocks deleted label i j).length) ≤
        ∑ i : Fin b, ∑ _j : Fin n, (blocks i).length := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact List.length_filter_le _ _
    _ = n * literalCount blocks := by simp [literalCount, Finset.mul_sum]

theorem compiled_storage_polynomial (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n)) (label : Fin n → Fin n) :
    storageUnits (compile blocks edges deleted label) ≤
      (n + 1) * literalCount blocks + n * n + edges.length + 3 * n + 2 * b + b * n := by
  have hd : deleted.card ≤ n := by simpa using Finset.card_le_univ deleted
  have hdem := demand_storage_bound blocks deleted
  have hblock := blocker_storage_bound edges deleted
  have hcell := cell_storage_bound blocks deleted label
  have hconf : (conflictInputs edges deleted).length ≤ edges.length := List.length_filter_le _ _
  simp only [storageUnits, compile, FiniteEqualityTable.vector_ofFn_get]
  rw [Nat.add_mul, Nat.one_mul]
  omega

end CompatibilityPush.SymbolicMatching
