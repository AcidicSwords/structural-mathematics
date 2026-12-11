import ResourceRemapping

namespace ResourcePush.GuardSource

open PvsNP.CNF UniversalPush.TransversalBlocking
open CompatibilityPush.ClusterMatching CompatibilityPush.ConditionedMatching
open scoped BigOperators

variable {n b : Nat}

def guard (edges : List (Fin n × Fin n)) (remaining : Finset (Fin n))
    (v : Fin n) : Finset (Fin n) :=
  remaining.filter (fun u => Adjacent edges u v)

/-- The acquisition scans every actual available atom in this source cell. -/
def candidates (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (label : Fin n → Fin n)
    (i : Fin b) (q : Fin n) : Finset (Fin n) :=
  (blocks i).toFinset.filter (fun v => label v = q ∧ Available edges deleted selected v)

def raw (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted remaining selected : Finset (Fin n)) (label : Fin n → Fin n)
    (i : Fin b) (q : Fin n) : Guards.Family n :=
  (candidates blocks edges deleted selected label i q).image (guard edges remaining)

def guards (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted remaining selected : Finset (Fin n)) (label : Fin n → Fin n)
    (i : Fin b) (q : Fin n) : Guards.Family n :=
  Guards.normalize (raw blocks edges deleted remaining selected label i q)

theorem mem_candidates (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (label : Fin n → Fin n) (i : Fin b) (q v : Fin n) :
    v ∈ candidates blocks edges deleted selected label i q ↔
      v ∈ blocks i ∧ label v = q ∧ Available edges deleted selected v := by
  simp [candidates]

theorem mem_raw (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted remaining selected : Finset (Fin n)) (label : Fin n → Fin n)
    (i : Fin b) (q : Fin n) (g : Finset (Fin n)) :
    g ∈ raw blocks edges deleted remaining selected label i q ↔
      ∃ v ∈ blocks i, label v = q ∧ Available edges deleted selected v ∧
        guard edges remaining v = g := by
  simp only [raw, Finset.mem_image, mem_candidates]
  constructor
  · rintro ⟨v, ⟨hv, hl, ha⟩, hg⟩
    exact ⟨v, hv, hl, ha, hg⟩
  · rintro ⟨v, hv, hl, ha, hg⟩
    exact ⟨v, ⟨hv, hl, ha⟩, hg⟩

/-- Every retained guard retains a real source witness, including its owner cell. -/
theorem retained_guard_has_source_witness (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected : Finset (Fin n))
    (label : Fin n → Fin n) (i : Fin b) (q : Fin n) (g : Finset (Fin n))
    (hg : g ∈ guards blocks edges deleted remaining selected label i q) :
    ∃ v ∈ blocks i, label v = q ∧ Available edges deleted selected v ∧
      guard edges remaining v = g :=
  (mem_raw blocks edges deleted remaining selected label i q g).mp
    (Guards.normalize_subset _ hg)

theorem guard_disjoint_iff (edges : List (Fin n × Fin n))
    (remaining suffix : Finset (Fin n)) (v : Fin n) (hS : suffix ⊆ remaining) :
    Disjoint (guard edges remaining v) suffix ↔ ∀ u ∈ suffix, ¬ Adjacent edges u v := by
  constructor
  · intro h u hu hadj
    exact (Finset.disjoint_left.mp h) (Finset.mem_filter.mpr ⟨hS hu, hadj⟩) hu
  · intro h
    apply Finset.disjoint_left.mpr
    intro u hu hs
    exact h u hs (Finset.mem_filter.mp hu).2

theorem available_union (edges : List (Fin n × Fin n))
    (deleted selected suffix : Finset (Fin n)) (v : Fin n) :
    Available edges deleted (selected ∪ suffix) v ↔
      Available edges deleted selected v ∧ ∀ u ∈ suffix, ¬ Adjacent edges u v := by
  constructor
  · rintro ⟨hv, ha⟩
    exact ⟨⟨hv, fun u hu => ha u (Finset.mem_union_left _ hu)⟩,
      fun u hu => ha u (Finset.mem_union_right _ hu)⟩
  · rintro ⟨⟨hv, ha⟩, hs⟩
    refine ⟨hv, ?_⟩
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact ha u h
    · exact hs u h

theorem raw_future_available_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected suffix : Finset (Fin n))
    (label : Fin n → Fin n) (i : Fin b) (q : Fin n) (hS : suffix ⊆ remaining) :
    Guards.Available (raw blocks edges deleted remaining selected label i q) suffix ↔
      ∃ v ∈ blocks i, label v = q ∧ Available edges deleted (selected ∪ suffix) v := by
  constructor
  · rintro ⟨g, hg, hdis⟩
    obtain ⟨v, hv, hl, ha, rfl⟩ := (mem_raw blocks edges deleted remaining selected label i q g).mp hg
    exact ⟨v, hv, hl, (available_union edges deleted selected suffix v).mpr
      ⟨ha, (guard_disjoint_iff edges remaining suffix v hS).mp hdis⟩⟩
  · rintro ⟨v, hv, hl, ha⟩
    obtain ⟨ha, hs⟩ := (available_union edges deleted selected suffix v).mp ha
    exact ⟨guard edges remaining v,
      (mem_raw blocks edges deleted remaining selected label i q _).mpr ⟨v, hv, hl, ha, rfl⟩,
      (guard_disjoint_iff edges remaining suffix v hS).mpr hs⟩

/-- Exact incidence for all future selections, before any legality restriction. -/
theorem future_available_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected suffix : Finset (Fin n))
    (label : Fin n → Fin n) (i : Fin b) (q : Fin n) (hS : suffix ⊆ remaining) :
    Guards.Available (guards blocks edges deleted remaining selected label i q) suffix ↔
      ∃ v ∈ blocks i, label v = q ∧ Available edges deleted (selected ∪ suffix) v := by
  rw [guards, Guards.available_normalize]
  exact raw_future_available_exact blocks edges deleted remaining selected suffix label i q hS

theorem available_insert (edges : List (Fin n × Fin n))
    (deleted selected : Finset (Fin n)) (p v : Fin n) :
    Available edges deleted (insert p selected) v ↔
      Available edges deleted selected v ∧ ¬ Adjacent edges p v := by
  simp only [Available, Finset.mem_insert, forall_eq_or_imp]
  tauto

theorem guard_erase (edges : List (Fin n × Fin n))
    (remaining : Finset (Fin n)) (p v : Fin n) :
    guard edges (remaining.erase p) v = (guard edges remaining v).erase p := by
  ext u
  simp [guard, and_assoc]

theorem raw_skip (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted remaining selected : Finset (Fin n)) (label : Fin n → Fin n)
    (i : Fin b) (q p : Fin n) :
    raw blocks edges deleted (remaining.erase p) selected label i q =
      Guards.skip (raw blocks edges deleted remaining selected label i q) p := by
  simp only [raw, Guards.skip, Finset.image_image]
  congr 1
  funext v
  exact guard_erase edges remaining p v

theorem raw_take (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted remaining selected : Finset (Fin n)) (label : Fin n → Fin n)
    (i : Fin b) (q p : Fin n) (hp : p ∈ remaining) :
    raw blocks edges deleted (remaining.erase p) (insert p selected) label i q =
      Guards.take (raw blocks edges deleted remaining selected label i q) p := by
  ext g
  constructor
  · intro hg
    obtain ⟨v, hv, hl, ha, hgv⟩ :=
      (mem_raw blocks edges deleted (remaining.erase p) (insert p selected) label i q g).mp hg
    obtain ⟨ha, hpa⟩ := (available_insert edges deleted selected p v).mp ha
    apply Finset.mem_image.mpr
    refine ⟨guard edges remaining v, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (mem_raw blocks edges deleted remaining selected label i q _).mpr
        ⟨v, hv, hl, ha, rfl⟩
    · intro hpg
      exact hpa (Finset.mem_filter.mp hpg).2
    · exact (guard_erase edges remaining p v).symm.trans hgv
  · intro hg
    obtain ⟨g₀, hg₀, hgg⟩ := Finset.mem_image.mp hg
    obtain ⟨hgraw, hpg⟩ := Finset.mem_filter.mp hg₀
    obtain ⟨v, hv, hl, ha, hgv⟩ :=
      (mem_raw blocks edges deleted remaining selected label i q g₀).mp hgraw
    apply (mem_raw blocks edges deleted (remaining.erase p) (insert p selected) label i q g).mpr
    refine ⟨v, hv, hl, (available_insert edges deleted selected p v).mpr ⟨ha, ?_⟩, ?_⟩
    · intro hpa
      apply hpg
      rw [← hgv]
      exact Finset.mem_filter.mpr ⟨hp, hpa⟩
    · rw [guard_erase, hgv, hgg]

theorem guards_skip (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted remaining selected : Finset (Fin n)) (label : Fin n → Fin n)
    (i : Fin b) (q p : Fin n) :
    guards blocks edges deleted (remaining.erase p) selected label i q =
      Guards.advance (guards blocks edges deleted remaining selected label i q) p false := by
  simp only [guards, Guards.advance, Bool.false_eq_true, ↓reduceIte]
  rw [raw_skip, Guards.normalize_skip]

theorem guards_take (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted remaining selected : Finset (Fin n)) (label : Fin n → Fin n)
    (i : Fin b) (q p : Fin n) (hp : p ∈ remaining) :
    guards blocks edges deleted (remaining.erase p) (insert p selected) label i q =
      Guards.advance (guards blocks edges deleted remaining selected label i q) p true := by
  simp only [guards, Guards.advance, ↓reduceIte]
  rw [raw_take blocks edges deleted remaining selected label i q p hp, Guards.normalize_take]

theorem source_transition_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected : Finset (Fin n))
    (label : Fin n → Fin n) (i : Fin b) (q p : Fin n) (take : Bool) (hp : p ∈ remaining) :
    guards blocks edges deleted (remaining.erase p) (HallPush.PrefixProfile.extend selected p take)
      label i q = Guards.advance (guards blocks edges deleted remaining selected label i q) p take := by
  cases take
  · exact guards_skip blocks edges deleted remaining selected label i q p
  · exact guards_take blocks edges deleted remaining selected label i q p hp

theorem safe_union_iff (edges : List (Fin n × Fin n))
    (remaining selected suffix : Finset (Fin n)) (hs : SafePins edges selected)
    (hS : suffix ⊆ remaining) :
    SafePins edges (selected ∪ suffix) ↔ SafePins edges suffix ∧
      Disjoint (HallPush.PrefixProfile.blockedIn edges remaining selected) suffix := by
  constructor
  · intro h
    constructor
    · intro e he hb
      exact h e he ⟨Finset.mem_union_right _ hb.1, Finset.mem_union_right _ hb.2⟩
    · apply Finset.disjoint_left.mpr
      intro v hv hvs
      obtain ⟨_, u, hu, hadj⟩ :=
        (HallPush.PrefixProfile.mem_blockedIn edges remaining selected v).mp hv
      rcases hadj with he | he
      · exact h (u, v) he ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ hvs⟩
      · exact h (v, u) he ⟨Finset.mem_union_right _ hvs, Finset.mem_union_left _ hu⟩
  · rintro ⟨hss, hdis⟩ e he ⟨hu, hv⟩
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · exact hs e he ⟨hu, hv⟩
    · apply (Finset.disjoint_left.mp hdis) _ hv
      exact (HallPush.PrefixProfile.mem_blockedIn edges remaining selected e.2).mpr
        ⟨hS hv, e.1, hu, Or.inl he⟩
    · apply (Finset.disjoint_left.mp hdis) _ hu
      exact (HallPush.PrefixProfile.mem_blockedIn edges remaining selected e.1).mpr
        ⟨hS hu, e.2, hv, Or.inr he⟩
    · exact hss e he ⟨hu, hv⟩

def CellMatching (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted remaining selected suffix : Finset (Fin n)) (label : Fin n → Fin n) : Prop :=
  Remapping.HasMatching (Demanded blocks (selected ∪ suffix))
    (fun i q => Guards.Available (guards blocks edges deleted remaining selected label i q) suffix)

/-- The guard network is exactly the existing checked source matching network. -/
theorem cellMatching_iff_network (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected suffix : Finset (Fin n))
    (label : Fin n → Fin n) (hS : suffix ⊆ remaining) (ht : selected ∪ suffix ⊆ deleted) :
    CellMatching blocks edges deleted remaining selected suffix label ↔
      CompatibilityPush.SymbolicMatching.NetworkMatchingAt
        (CompatibilityPush.SymbolicMatching.compile blocks edges deleted label) (selected ∪ suffix) := by
  let q := CompatibilityPush.SymbolicMatching.compile blocks edges deleted label
  constructor
  · rintro ⟨M⟩
    let asDemand : CompatibilityPush.SymbolicMatching.DemandIndex q (selected ∪ suffix) →
        {i // Demanded blocks (selected ∪ suffix) i} := fun i =>
      ⟨i.val, (CompatibilityPush.SymbolicMatching.demandValue_exact
        blocks edges deleted (selected ∪ suffix) label ht i.val).mp i.property⟩
    refine ⟨fun i => M.pick (asDemand i), ?_, ?_⟩
    · intro i j hij
      exact Subtype.ext (congrArg
        (fun x : {i // Demanded blocks (selected ∪ suffix) i} => x.val) (M.injective hij))
    · intro i
      apply (CompatibilityPush.SymbolicMatching.incidenceValue_exact
        blocks edges deleted (selected ∪ suffix) label ht i.val _).mpr
      exact (future_available_exact blocks edges deleted remaining selected suffix label i.val _ hS).mp
        (M.valid (asDemand i))
  · rintro ⟨route, hinj, hvalid⟩
    let asIndex : {i // Demanded blocks (selected ∪ suffix) i} →
        CompatibilityPush.SymbolicMatching.DemandIndex q (selected ∪ suffix) := fun i =>
      ⟨i.val, (CompatibilityPush.SymbolicMatching.demandValue_exact
        blocks edges deleted (selected ∪ suffix) label ht i.val).mpr i.property⟩
    refine ⟨⟨fun i => route (asIndex i), ?_, ?_⟩⟩
    · intro i j hij
      exact Subtype.ext (congrArg
        (fun x : CompatibilityPush.SymbolicMatching.DemandIndex q (selected ∪ suffix) => x.val)
        (hinj hij))
    · intro i
      apply (future_available_exact blocks edges deleted remaining selected suffix label i.val _ hS).mpr
      exact (CompatibilityPush.SymbolicMatching.incidenceValue_exact
        blocks edges deleted (selected ∪ suffix) label ht i.val _).mp (hvalid (asIndex i))

/-- Ownership and a checked exterior clique partition are retained explicitly.
The receiver is source satisfiability, with actual fixed-pin model recovery. -/
theorem conditioned_source_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected suffix : Finset (Fin n))
    (label : Fin n → Fin n) (hS : suffix ⊆ remaining) (ht : selected ∪ suffix ⊆ deleted)
    (ho : Owners blocks) (hl : Loopless edges) (hc : OutsidePartition edges deleted label) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted (selected ∪ suffix) w) ↔
      SafePins edges (selected ∪ suffix) ∧
        CellMatching blocks edges deleted remaining selected suffix label := by
  rw [CompatibilityPush.SymbolicMatching.conditioned_symbolic_exact
    blocks edges deleted (selected ∪ suffix) label ht ho hl hc]
  rw [CompatibilityPush.SymbolicMatching.safeValue_exact
    blocks edges deleted (selected ∪ suffix) label ht]
  rw [CompatibilityPush.SymbolicMatching.matching_iff_network
    blocks edges deleted (selected ∪ suffix) label ht]
  rw [cellMatching_iff_network blocks edges deleted remaining selected suffix label hS ht]

theorem matching_recovers_source_model (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected suffix : Finset (Fin n))
    (label : Fin n → Fin n) (hS : suffix ⊆ remaining) (ht : selected ∪ suffix ⊆ deleted)
    (ho : Owners blocks) (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (hs : SafePins edges (selected ∪ suffix))
    (hm : CellMatching blocks edges deleted remaining selected suffix label) :
    ∃ w, Sat w (source blocks edges) ∧ Pins deleted (selected ∪ suffix) w :=
  (conditioned_source_exact blocks edges deleted remaining selected suffix label hS ht ho hl hc).mpr
    ⟨hs, hm⟩

theorem demanded_union_iff (blocks : Fin b → List (Fin n))
    (selected suffix : Finset (Fin n)) (i : Fin b) :
    Demanded blocks (selected ∪ suffix) i ↔
      Remapping.Demand
        (fun j => j ∈ CompatibilityPush.PinProfile.coveredBlocks blocks selected)
        (fun j => j ∈ CompatibilityPush.PinProfile.coveredBlocks blocks suffix) i := by
  simp only [Demanded, Remapping.Demand, CompatibilityPush.PinProfile.mem_coveredBlocks]
  constructor
  · intro h
    exact ⟨fun ⟨v, hv, hs⟩ => h ⟨v, hv, Finset.mem_union_left _ hs⟩,
      fun ⟨v, hv, hs⟩ => h ⟨v, hv, Finset.mem_union_right _ hs⟩⟩
  · rintro ⟨hsel, hsuf⟩ ⟨v, hv, hm⟩
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hsel ⟨v, hv, hm⟩
    · exact hsuf ⟨v, hv, hm⟩

def sourceState (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted remaining selected : Finset (Fin n)) (label : Fin n → Fin n) :
    Remapping.State (Fin b) (Fin n) n where
  covered := fun i => i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks selected
  blocked := HallPush.PrefixProfile.blockedIn edges remaining selected
  guards := guards blocks edges deleted remaining selected label

theorem sourceState_transition_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected : Finset (Fin n))
    (label : Fin n → Fin n) (p : Fin n) (take : Bool) (hp : p ∈ remaining) :
    sourceState blocks edges deleted (remaining.erase p)
      (HallPush.PrefixProfile.extend selected p take) label =
      Remapping.advanceState p take (fun i => p ∈ blocks i)
        (HallPush.PrefixProfile.blockedIn edges remaining {p})
        (sourceState blocks edges deleted remaining selected label) := by
  have hcov : (fun i => i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks
      (HallPush.PrefixProfile.extend selected p take)) =
      fun i => i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks selected ∨
        take = true ∧ p ∈ blocks i := by
    funext i
    apply propext
    cases take
    · simp [HallPush.PrefixProfile.extend]
    · rw [HallPush.PrefixProfile.extend]
      simp [HallPush.PrefixProfile.covered_insert,
        CompatibilityPush.PinProfile.mem_coveredBlocks]
  have hblock : HallPush.PrefixProfile.blockedIn edges (remaining.erase p)
      (HallPush.PrefixProfile.extend selected p take) =
      (HallPush.PrefixProfile.blockedIn edges remaining selected ∪
        if take then HallPush.PrefixProfile.blockedIn edges remaining {p} else ∅).erase p := by
    cases take <;> simp [HallPush.PrefixProfile.extend,
      HallPush.PrefixProfile.blocked_erase_remaining, HallPush.PrefixProfile.blocked_insert,
      Finset.erase_union_distrib]
  have hg : guards blocks edges deleted (remaining.erase p)
      (HallPush.PrefixProfile.extend selected p take) label =
      fun i q => Guards.advance (guards blocks edges deleted remaining selected label i q) p take := by
    funext i q
    exact source_transition_exact blocks edges deleted remaining selected label i q p take hp
  simp only [sourceState, Remapping.advanceState, Remapping.transformState]
  rw [hcov, hblock, hg]

theorem successful_iff_source_model (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected suffix : Finset (Fin n))
    (label : Fin n → Fin n) (hS : suffix ⊆ remaining) (ht : selected ∪ suffix ⊆ deleted)
    (hs : SafePins edges selected) (ho : Owners blocks) (hl : Loopless edges)
    (hc : OutsidePartition edges deleted label) :
    Remapping.Successful (sourceState blocks edges deleted remaining selected label)
      (fun S i => i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks S)
      (SafePins edges) suffix ↔
        ∃ w, Sat w (source blocks edges) ∧ Pins deleted (selected ∪ suffix) w := by
  have hd : Remapping.Demand
      (fun i => i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks selected)
      (fun i => i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks suffix) =
      Demanded blocks (selected ∪ suffix) := by
    funext i
    exact propext (demanded_union_iff blocks selected suffix i).symm
  change (SafePins edges suffix ∧
      Disjoint (HallPush.PrefixProfile.blockedIn edges remaining selected) suffix ∧
      Remapping.HasMatching _ _) ↔ _
  dsimp only [sourceState]
  rw [hd, ← and_assoc, ← safe_union_iff edges remaining selected suffix hs hS]
  exact (conditioned_source_exact blocks edges deleted remaining selected suffix label hS ht ho hl hc).symm

/-- A concrete source-derived allocation transports every legal suffix model.
No receiver inspecting atom identity or model multiplicity is asserted. -/
theorem certificate_transports_source_model (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining first second suffix : Finset (Fin n))
    (label : Fin n → Fin n) (hS : suffix ⊆ remaining)
    (ht1 : first ∪ suffix ⊆ deleted) (ht2 : second ∪ suffix ⊆ deleted)
    (hs1 : SafePins edges first) (hs2 : SafePins edges second)
    (ho : Owners blocks) (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (certificate : Remapping.Certificate (sourceState blocks edges deleted remaining first label)
      (sourceState blocks edges deleted remaining second label)) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted (first ∪ suffix) w) →
      ∃ w, Sat w (source blocks edges) ∧ Pins deleted (second ∪ suffix) w := by
  intro hm
  apply (successful_iff_source_model blocks edges deleted remaining second suffix label
    hS ht2 hs2 ho hl hc).mp
  apply Remapping.certificate_simulates certificate
    (fun S i => i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks S) (SafePins edges) suffix
  exact (successful_iff_source_model blocks edges deleted remaining first suffix label
    hS ht1 hs1 ho hl hc).mpr hm

theorem guard_subset_remaining (edges : List (Fin n × Fin n))
    (remaining : Finset (Fin n)) (v : Fin n) : guard edges remaining v ⊆ remaining :=
  Finset.filter_subset _ _

theorem retained_guard_subset_remaining (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected : Finset (Fin n))
    (label : Fin n → Fin n) (i : Fin b) (q : Fin n) (g : Finset (Fin n))
    (hg : g ∈ guards blocks edges deleted remaining selected label i q) : g ⊆ remaining := by
  obtain ⟨v, _, _, _, rfl⟩ := retained_guard_has_source_witness
    blocks edges deleted remaining selected label i q g hg
  exact guard_subset_remaining edges remaining v

theorem cell_guard_count_le (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected : Finset (Fin n))
    (label : Fin n → Fin n) (i : Fin b) (q : Fin n) :
    (guards blocks edges deleted remaining selected label i q).card ≤ (blocks i).length := by
  calc
    (guards blocks edges deleted remaining selected label i q).card ≤
        (raw blocks edges deleted remaining selected label i q).card :=
      Finset.card_le_card (Guards.normalize_subset _)
    _ ≤ (candidates blocks edges deleted selected label i q).card := Finset.card_image_le
    _ ≤ (blocks i).toFinset.card := Finset.card_filter_le _ _
    _ ≤ (blocks i).length := List.toFinset_card_le _

theorem total_guard_count_le (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected : Finset (Fin n))
    (label : Fin n → Fin n) :
    (∑ i : Fin b, ∑ q : Fin n,
      (guards blocks edges deleted remaining selected label i q).card) ≤
      n * ∑ i : Fin b, (blocks i).length := by
  calc
    (∑ i : Fin b, ∑ q : Fin n,
        (guards blocks edges deleted remaining selected label i q).card) ≤
        ∑ i : Fin b, ∑ _q : Fin n, (blocks i).length := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro q _
      exact cell_guard_count_le blocks edges deleted remaining selected label i q
    _ = n * ∑ i : Fin b, (blocks i).length := by simp [Finset.mul_sum]

namespace Controls

def blocks : Fin 1 → List (Fin 3) := fun _ => [1, 2]
def edges : List (Fin 3 × Fin 3) := [(0, 1), (1, 2)]
def label : Fin 3 → Fin 3 := fun _ => 0
def deleted : Finset (Fin 3) := {0}

def pinnedCount (selected : Finset (Fin 3)) : Nat :=
  (Finset.univ.filter (fun w : Fin 3 → Bool =>
    Sat w (source blocks edges) ∧ ∀ v ∈ deleted, w v = decide (v ∈ selected))).card

theorem counter_source_owned : Owners blocks := by decide
theorem counter_source_loopless : Loopless edges := by
  unfold Loopless
  decide
theorem counter_source_clique : OutsidePartition edges deleted label := by
  constructor
  · intro e _ _ _
    rfl
  · intro u v hu hv hne _
    fin_cases u <;> fin_cases v <;> simp_all [deleted, edges, Adjacent]

theorem terminal_guards_equal :
    guards blocks edges deleted ∅ ∅ label = guards blocks edges deleted ∅ {0} label := by decide

theorem terminal_source_keys_equal :
    sourceState blocks edges deleted ∅ ∅ label = sourceState blocks edges deleted ∅ {0} label := by
  have hc : CompatibilityPush.PinProfile.coveredBlocks blocks ∅ =
      CompatibilityPush.PinProfile.coveredBlocks blocks {0} := by decide
  simp only [sourceState, hc, terminal_guards_equal, HallPush.PrefixProfile.blockedIn,
    Finset.filter_empty]

theorem equal_guard_keys_do_not_preserve_counts :
    pinnedCount ∅ = 2 ∧ pinnedCount {0} = 1 := by decide

theorem arbitrary_atom_goal_is_not_preserved :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted ∅ w ∧ w 1 = true) ∧
    ¬ (∃ w, Sat w (source blocks edges) ∧ Pins deleted {0} w ∧ w 1 = true) := by
  unfold Pins
  decide

end Controls

theorem chain_transports_source_model (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining first second suffix : Finset (Fin n))
    (label : Fin n → Fin n) (hS : suffix ⊆ remaining)
    (ht1 : first ∪ suffix ⊆ deleted) (ht2 : second ∪ suffix ⊆ deleted)
    (hs1 : SafePins edges first) (hs2 : SafePins edges second)
    (ho : Owners blocks) (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (chain : Remapping.CheckedChain (sourceState blocks edges deleted remaining first label)
      (sourceState blocks edges deleted remaining second label)) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted (first ∪ suffix) w) →
      ∃ w, Sat w (source blocks edges) ∧ Pins deleted (second ∪ suffix) w := by
  intro hm
  apply (successful_iff_source_model blocks edges deleted remaining second suffix label
    hS ht2 hs2 ho hl hc).mp
  apply Remapping.checkedChain_simulates
    (fun S i => i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks S) (SafePins edges) chain suffix
  exact (successful_iff_source_model blocks edges deleted remaining first suffix label
    hS ht1 hs1 ho hl hc).mpr hm

theorem equal_source_keys_have_equal_successors (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining first second : Finset (Fin n))
    (label : Fin n → Fin n)
    (h : sourceState blocks edges deleted remaining first label =
      sourceState blocks edges deleted remaining second label)
    (p : Fin n) (take : Bool) (hp : p ∈ remaining) :
    sourceState blocks edges deleted (remaining.erase p)
      (HallPush.PrefixProfile.extend first p take) label =
    sourceState blocks edges deleted (remaining.erase p)
      (HallPush.PrefixProfile.extend second p take) label := by
  rw [sourceState_transition_exact blocks edges deleted remaining first label p take hp,
    sourceState_transition_exact blocks edges deleted remaining second label p take hp, h]

theorem equal_source_keys_preserve_suffix_models (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining first second suffix : Finset (Fin n))
    (label : Fin n → Fin n) (hS : suffix ⊆ remaining)
    (ht1 : first ∪ suffix ⊆ deleted) (ht2 : second ∪ suffix ⊆ deleted)
    (hs1 : SafePins edges first) (hs2 : SafePins edges second)
    (ho : Owners blocks) (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (h : sourceState blocks edges deleted remaining first label =
      sourceState blocks edges deleted remaining second label) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted (first ∪ suffix) w) ↔
      ∃ w, Sat w (source blocks edges) ∧ Pins deleted (second ∪ suffix) w := by
  rw [← successful_iff_source_model blocks edges deleted remaining first suffix label
    hS ht1 hs1 ho hl hc, ← successful_iff_source_model blocks edges deleted remaining second
    suffix label hS ht2 hs2 ho hl hc, h]

/-- The actual compact key omits every covered row.  The conditional is a
finite membership test, so this source acquisition remains computable. -/
def compactSourceState (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted remaining selected : Finset (Fin n)) (label : Fin n → Fin n) :
    Remapping.State (Fin b) (Fin n) n where
  covered := fun i => i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks selected
  blocked := HallPush.PrefixProfile.blockedIn edges remaining selected
  guards := fun i q => if i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks selected then ∅
    else guards blocks edges deleted remaining selected label i q

theorem compactSourceState_eq_mask (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected : Finset (Fin n))
    (label : Fin n → Fin n) :
    compactSourceState blocks edges deleted remaining selected label =
      Remapping.maskCovered (sourceState blocks edges deleted remaining selected label) := by
  classical
  unfold compactSourceState Remapping.maskCovered sourceState
  congr 1
  funext i q
  by_cases hi : i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks selected <;> simp [hi]

/-- Masking newly covered rows commutes exactly with the source transition. -/
theorem compact_source_transition_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected : Finset (Fin n))
    (label : Fin n → Fin n) (p : Fin n) (take : Bool) (hp : p ∈ remaining) :
    compactSourceState blocks edges deleted (remaining.erase p)
      (HallPush.PrefixProfile.extend selected p take) label =
      Remapping.maskCovered (Remapping.advanceState p take (fun i => p ∈ blocks i)
        (HallPush.PrefixProfile.blockedIn edges remaining {p})
        (compactSourceState blocks edges deleted remaining selected label)) := by
  rw [compactSourceState_eq_mask, compactSourceState_eq_mask,
    Remapping.maskCovered_advance, sourceState_transition_exact blocks edges deleted
      remaining selected label p take hp]

theorem compact_successful_iff_source_model (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected suffix : Finset (Fin n))
    (label : Fin n → Fin n) (hS : suffix ⊆ remaining) (ht : selected ∪ suffix ⊆ deleted)
    (hs : SafePins edges selected) (ho : Owners blocks) (hl : Loopless edges)
    (hc : OutsidePartition edges deleted label) :
    Remapping.Successful (compactSourceState blocks edges deleted remaining selected label)
      (fun S i => i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks S)
      (SafePins edges) suffix ↔
        ∃ w, Sat w (source blocks edges) ∧ Pins deleted (selected ∪ suffix) w := by
  rw [compactSourceState_eq_mask, Remapping.maskCovered_successful_iff]
  exact successful_iff_source_model blocks edges deleted remaining selected suffix label
    hS ht hs ho hl hc

theorem compact_certificate_transports_source_model (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining first second suffix : Finset (Fin n))
    (label : Fin n → Fin n) (hS : suffix ⊆ remaining)
    (ht1 : first ∪ suffix ⊆ deleted) (ht2 : second ∪ suffix ⊆ deleted)
    (hs1 : SafePins edges first) (hs2 : SafePins edges second)
    (ho : Owners blocks) (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (certificate : Remapping.Certificate (compactSourceState blocks edges deleted remaining first label)
      (compactSourceState blocks edges deleted remaining second label)) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted (first ∪ suffix) w) →
      ∃ w, Sat w (source blocks edges) ∧ Pins deleted (second ∪ suffix) w := by
  intro hm
  apply (compact_successful_iff_source_model blocks edges deleted remaining second suffix label
    hS ht2 hs2 ho hl hc).mp
  apply Remapping.certificate_simulates certificate
    (fun S i => i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks S) (SafePins edges) suffix
  exact (compact_successful_iff_source_model blocks edges deleted remaining first suffix label
    hS ht1 hs1 ho hl hc).mpr hm

theorem compact_chain_transports_source_model (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining first second suffix : Finset (Fin n))
    (label : Fin n → Fin n) (hS : suffix ⊆ remaining)
    (ht1 : first ∪ suffix ⊆ deleted) (ht2 : second ∪ suffix ⊆ deleted)
    (hs1 : SafePins edges first) (hs2 : SafePins edges second)
    (ho : Owners blocks) (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (chain : Remapping.CheckedChain (compactSourceState blocks edges deleted remaining first label)
      (compactSourceState blocks edges deleted remaining second label)) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted (first ∪ suffix) w) →
      ∃ w, Sat w (source blocks edges) ∧ Pins deleted (second ∪ suffix) w := by
  intro hm
  apply (compact_successful_iff_source_model blocks edges deleted remaining second suffix label
    hS ht2 hs2 ho hl hc).mp
  apply Remapping.checkedChain_simulates
    (fun S i => i ∈ CompatibilityPush.PinProfile.coveredBlocks blocks S) (SafePins edges) chain suffix
  exact (compact_successful_iff_source_model blocks edges deleted remaining first suffix label
    hS ht1 hs1 ho hl hc).mpr hm

theorem equal_compact_keys_have_equal_successors (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining first second : Finset (Fin n))
    (label : Fin n → Fin n)
    (h : compactSourceState blocks edges deleted remaining first label =
      compactSourceState blocks edges deleted remaining second label)
    (p : Fin n) (take : Bool) (hp : p ∈ remaining) :
    compactSourceState blocks edges deleted (remaining.erase p)
      (HallPush.PrefixProfile.extend first p take) label =
    compactSourceState blocks edges deleted (remaining.erase p)
      (HallPush.PrefixProfile.extend second p take) label := by
  rw [compact_source_transition_exact blocks edges deleted remaining first label p take hp,
    compact_source_transition_exact blocks edges deleted remaining second label p take hp, h]

def Allowed (state : Remapping.State (Fin b) (Fin n) n) (p : Fin n) (take : Bool) : Prop :=
  take = false ∨ p ∉ state.blocked

theorem compact_allowed_exact (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining selected : Finset (Fin n))
    (label : Fin n → Fin n) (p : Fin n) (take : Bool) (hp : p ∈ remaining)
    (hs : SafePins edges selected) (hl : Loopless edges) :
    Allowed (compactSourceState blocks edges deleted remaining selected label) p take ↔
      SafePins edges (HallPush.PrefixProfile.extend selected p take) := by
  cases take
  · simp [Allowed, HallPush.PrefixProfile.extend, hs]
  · simpa [Allowed, compactSourceState, HallPush.PrefixProfile.extend] using
      (HallPush.PrefixProfile.safe_insert_iff_unblocked edges remaining selected p hl hs hp).symm

theorem equal_compact_keys_have_equal_allowed (A B : Remapping.State (Fin b) (Fin n) n)
    (h : A = B) (p : Fin n) (take : Bool) : Allowed A p take ↔ Allowed B p take := by
  rw [h]

theorem equal_compact_keys_preserve_suffix_models (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted remaining first second suffix : Finset (Fin n))
    (label : Fin n → Fin n) (hS : suffix ⊆ remaining)
    (ht1 : first ∪ suffix ⊆ deleted) (ht2 : second ∪ suffix ⊆ deleted)
    (hs1 : SafePins edges first) (hs2 : SafePins edges second)
    (ho : Owners blocks) (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (h : compactSourceState blocks edges deleted remaining first label =
      compactSourceState blocks edges deleted remaining second label) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted (first ∪ suffix) w) ↔
      ∃ w, Sat w (source blocks edges) ∧ Pins deleted (second ∪ suffix) w := by
  rw [← compact_successful_iff_source_model blocks edges deleted remaining first suffix label
    hS ht1 hs1 ho hl hc, ← compact_successful_iff_source_model blocks edges deleted remaining second
    suffix label hS ht2 hs2 ho hl hc, h]

namespace StrictCompression

def blocks : Fin 2 → List (Fin 4) := fun i => if i = 0 then [0, 1] else [2, 3]
def edges : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (1, 3), (2, 3)]
def deleted : Finset (Fin 4) := {0, 1}
def label : Fin 4 → Fin 4 := fun _ => 0

theorem source_owned : Owners blocks := by decide
theorem source_loopless : Loopless edges := by
  unfold Loopless
  decide
theorem source_clique : OutsidePartition edges deleted label := by
  constructor
  · intro e _ _ _
    rfl
  · intro u v hu hv hne _
    fin_cases u <;> fin_cases v <;> simp_all [deleted, edges, Adjacent]

theorem guard_keys_merge :
    sourceState blocks edges deleted ∅ {0} label = sourceState blocks edges deleted ∅ {1} label := by
  have hc : CompatibilityPush.PinProfile.coveredBlocks blocks {0} =
      CompatibilityPush.PinProfile.coveredBlocks blocks {1} := by decide
  have hg : guards blocks edges deleted ∅ {0} label =
      guards blocks edges deleted ∅ {1} label := by decide
  simp only [sourceState, hc, hg, HallPush.PrefixProfile.blockedIn, Finset.filter_empty]

theorem old_profiles_incomparable :
    ¬ CompatibilityPush.PinProfile.Dominates blocks edges deleted {0} {1} ∧
    ¬ CompatibilityPush.PinProfile.Dominates blocks edges deleted {1} {0} := by
  unfold CompatibilityPush.PinProfile.Dominates
  decide

end StrictCompression

end ResourcePush.GuardSource
