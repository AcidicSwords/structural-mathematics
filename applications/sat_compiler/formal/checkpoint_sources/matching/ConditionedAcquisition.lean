import ConditionedMatching
import ClusterRecognition

/-! A clique partition outside a deleted set makes every conditioned branch
enter the actual matching recognizer. The surviving boundary graph is an induced
subgraph, with inactive atoms given distinct isolated labels. -/

namespace CompatibilityPush.ConditionedMatching

open PvsNP.CNF UniversalPush.TransversalBlocking
open CompatibilityPush.ClusterMatching

variable {n b : Nat}

theorem residual_owners (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (ho : Owners blocks) : Owners (residualParsed blocks edges deleted selected).blockFn := by
  intro i j v hi hj
  let ids := (List.finRange b).filter (fun i => decide (Demanded blocks selected i))
  have hlen : (residualParsed blocks edges deleted selected).blocks.length = ids.length := by
    simp [residualParsed, residualBlocks, ids]
  let ii : Fin ids.length := ⟨i.val, by simpa only [hlen] using i.isLt⟩
  let jj : Fin ids.length := ⟨j.val, by simpa only [hlen] using j.isLt⟩
  have hi' : v ∈ (blocks (ids.get ii)).filter
      (fun x => decide (Active blocks edges deleted selected x)) := by
    change v ∈ (ids.map (fun k => (blocks k).filter
      (fun x => decide (Active blocks edges deleted selected x))))[i.val]'
        (by simpa only [List.length_map] using ii.isLt) at hi
    rw [List.getElem_map] at hi
    exact hi
  have hj' : v ∈ (blocks (ids.get jj)).filter
      (fun x => decide (Active blocks edges deleted selected x)) := by
    change v ∈ (ids.map (fun k => (blocks k).filter
      (fun x => decide (Active blocks edges deleted selected x))))[j.val]'
        (by simpa only [List.length_map] using jj.isLt) at hj
    rw [List.getElem_map] at hj
    exact hj
  have heq : ids.get ii = ids.get jj :=
    ho _ _ v (List.mem_filter.mp hi').1 (List.mem_filter.mp hj').1
  have hnodup : ids.Nodup := (List.nodup_finRange b).filter _
  apply Fin.ext
  exact hnodup.eq_of_getElem_eq ii.isLt jj.isLt heq

def OutsidePartition {A : Type} (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → A) : Prop :=
  (∀ e ∈ edges, e.1 ∉ deleted → e.2 ∉ deleted → label e.1 = label e.2) ∧
  (∀ u v, u ∉ deleted → v ∉ deleted → u ≠ v → label u = label v → Adjacent edges u v)

theorem conditioned_acquisition_succeeds {A : Type} [DecidableEq A]
    (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (label : Fin n → A)
    (ho : Owners blocks) (hl : Loopless edges) (hc : OutsidePartition edges deleted label) :
    acquire (residualParsed blocks edges deleted selected).blockFn
      (residualParsed blocks edges deleted selected).edges =
      some (components (residualEdges blocks edges deleted selected)).table := by
  let active := Active blocks edges deleted selected
  let tag : Fin n → A ⊕ Fin n := fun v => if active v then .inl (label v) else .inr v
  apply acquire_complete_from_label _ _ tag (residual_owners blocks edges deleted selected ho)
  · intro e he
    exact hl e (List.mem_filter.mp he).1
  · intro e he
    obtain ⟨hem, hactive⟩ := List.mem_filter.mp he
    have ha : active e.1 ∧ active e.2 := of_decide_eq_true hactive
    have hlabel := hc.1 e hem ha.1.1.1 ha.2.1.1
    simp [tag, ha.1, ha.2, hlabel]
  · intro u v hne heq
    by_cases hu : active u
    · by_cases hv : active v
      · have he : label u = label v := by simpa [tag, hu, hv] using heq
        have hadj := hc.2 u v hu.1.1 hv.1.1 hne he
        rcases hadj with h | h
        · left
          exact List.mem_filter.mpr ⟨h, by simpa only [decide_eq_true_eq] using And.intro hu hv⟩
        · right
          exact List.mem_filter.mpr ⟨h, by simpa only [decide_eq_true_eq] using And.intro hv hu⟩
      · simp [tag, hu, hv] at heq
    · by_cases hv : active v
      · simp [tag, hu, hv] at heq
      · have he : u = v := by simpa [tag, hu, hv] using heq
        exact False.elim (hne he)

/-- The source-side structural hypothesis now discharges every branch acquisition.
The number of branches remains exactly 2^|deleted|, not an uncharged oracle. -/
theorem modulator_matching_cover {A : Type} [DecidableEq A]
    (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → A)
    (ho : Owners blocks) (hl : Loopless edges) (hc : OutsidePartition edges deleted label) :
    Satisfiable (source blocks edges) ↔
      ∃ selected ∈ deleted.powerset, SafePins edges selected ∧ ∃ pick,
        Selection (residualParsed blocks edges deleted selected).blockFn
          (representative (residualEdges blocks edges deleted selected)) pick := by
  rw [finite_conditioning_cover blocks edges deleted]
  constructor
  · rintro ⟨selected, hmem, hsafe, hs⟩
    have ha := conditioned_acquisition_succeeds blocks edges deleted selected label ho hl hc
    rw [residualSource_eq_source] at hs
    exact ⟨selected, hmem, hsafe, (acquired_satisfiable_iff _ _ _ ha).mp hs⟩
  · rintro ⟨selected, hmem, hsafe, pick, hp⟩
    have ha := conditioned_acquisition_succeeds blocks edges deleted selected label ho hl hc
    refine ⟨selected, hmem, hsafe, ?_⟩
    rw [residualSource_eq_source]
    exact (acquired_satisfiable_iff _ _ _ ha).mpr ⟨pick, hp⟩

theorem deleting_all_is_partition (edges : List (Fin n × Fin n)) :
    OutsidePartition edges Finset.univ (fun _ : Fin n => ()) := by
  constructor
  · intro e _ he
    exact False.elim (he (Finset.mem_univ e.1))
  · intro u _ hu
    exact False.elim (hu (Finset.mem_univ u))

theorem universal_finite_matching_cover (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (ho : Owners blocks) (hl : Loopless edges) :
    Satisfiable (source blocks edges) ↔
      ∃ selected ∈ (Finset.univ : Finset (Fin n)).powerset, SafePins edges selected ∧ ∃ pick,
        Selection (residualParsed blocks edges Finset.univ selected).blockFn
          (representative (residualEdges blocks edges Finset.univ selected)) pick :=
  modulator_matching_cover blocks edges Finset.univ (fun _ => ()) ho hl
    (deleting_all_is_partition edges)

theorem universal_conditioning_case_count :
    (Finset.univ : Finset (Fin n)).powerset.card = 2 ^ n := by simp

end CompatibilityPush.ConditionedMatching
