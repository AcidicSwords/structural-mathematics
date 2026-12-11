import SymbolicMatching
import HallFinite
import Mathlib.Data.Fintype.Prod

/-!
# Symbolic Hall boundaries for a shared matching interface

A cut is indexed by fixed source rows and fixed resources.  Its truth value is
a predicate on the parameter assignment, so one failed matching can reject an
entire parameter region.  The complete finite cut family characterizes matching
exactly.  No polynomial bound on the number of required cuts is asserted.
-/

namespace CompatibilityPush.SymbolicHall

open PvsNP.CNF UniversalPush UniversalPush.TransversalBlocking
open CompatibilityPush.ClusterMatching CompatibilityPush.ConditionedMatching
open CompatibilityPush.SymbolicMatching

variable {n b : Nat}

def resources (q : Interface n b) (selected : Finset (Fin n)) (i : Fin b) : Finset (Fin n) :=
  Finset.univ.filter (fun j => incidenceValue q selected i j = true)

def neighbors (q : Interface n b) (selected : Finset (Fin n))
    (rows : Finset (Fin b)) : Finset (Fin n) := rows.biUnion (resources q selected)

theorem mem_resources (q : Interface n b) (selected : Finset (Fin n))
    (i : Fin b) (j : Fin n) :
    j ∈ resources q selected i ↔ incidenceValue q selected i j = true := by
  simp [resources]

theorem mem_neighbors (q : Interface n b) (selected : Finset (Fin n))
    (rows : Finset (Fin b)) (j : Fin n) :
    j ∈ neighbors q selected rows ↔ ∃ i ∈ rows, incidenceValue q selected i j = true := by
  simp [neighbors, mem_resources]

def AllDemanded (q : Interface n b) (selected : Finset (Fin n))
    (rows : Finset (Fin b)) : Prop :=
  ∀ i ∈ rows, demandValue q selected i = true

/-- Every demanded row in `rows` must use one of too few resources. -/
def HallRegion (q : Interface n b) (selected : Finset (Fin n))
    (rows : Finset (Fin b)) (reserve : Finset (Fin n)) : Prop :=
  AllDemanded q selected rows ∧ neighbors q selected rows ⊆ reserve ∧
    reserve.card < rows.card

theorem matching_iff_demand_hall (q : Interface n b) (selected : Finset (Fin n)) :
    NetworkMatchingAt q selected ↔
      ∀ s : Finset (DemandIndex q selected),
        s.card ≤ (s.biUnion (fun i => resources q selected i.val)).card := by
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  simp only [NetworkMatchingAt, mem_resources]

theorem matching_card_bound (q : Interface n b) (selected : Finset (Fin n))
    (rows : Finset (Fin b)) (reserve : Finset (Fin n))
    (hm : NetworkMatchingAt q selected) (hd : AllDemanded q selected rows)
    (hr : neighbors q selected rows ⊆ reserve) : rows.card ≤ reserve.card := by
  classical
  obtain ⟨route, hinj, hroute⟩ := hm
  let f : {i // i ∈ rows} → {j // j ∈ reserve} := fun i =>
    ⟨route ⟨i.val, hd i.val i.property⟩,
      hr ((mem_neighbors q selected rows _).mpr
        ⟨i.val, i.property, hroute ⟨i.val, hd i.val i.property⟩⟩)⟩
  have hf : Function.Injective f := by
    intro i j heq
    apply Subtype.ext
    have he := congrArg Subtype.val heq
    have hrow := hinj he
    exact congrArg (fun k : DemandIndex q selected => k.val) hrow
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem matching_forbids_region (q : Interface n b) (selected : Finset (Fin n))
    (rows : Finset (Fin b)) (reserve : Finset (Fin n))
    (hm : NetworkMatchingAt q selected) : ¬ HallRegion q selected rows reserve := by
  rintro ⟨hd, hr, hlt⟩
  exact Nat.not_lt_of_ge (matching_card_bound q selected rows reserve hm hd hr) hlt

theorem matching_iff_no_hall_region (q : Interface n b) (selected : Finset (Fin n)) :
    NetworkMatchingAt q selected ↔
      ∀ rows reserve, ¬ HallRegion q selected rows reserve := by
  constructor
  · exact fun hm rows reserve => matching_forbids_region q selected rows reserve hm
  · intro hnone
    apply (matching_iff_demand_hall q selected).mpr
    intro s
    let rows := s.image (fun i => i.val)
    let reserve := s.biUnion (fun i => resources q selected i.val)
    have hd : AllDemanded q selected rows := by
      intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact k.property
    have hr : neighbors q selected rows ⊆ reserve := by
      intro j hj
      obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_biUnion.mpr ⟨k, hk, hij⟩
    have hc : rows.card = s.card := Finset.card_image_of_injective s Subtype.coe_injective
    by_contra hle
    exact hnone rows reserve ⟨hd, hr, by simpa only [hc] using Nat.lt_of_not_ge hle⟩

/-- A failed parameter has an exact Hall separator using original row and
resource identifiers; this is finite existence, not a search-time theorem. -/
theorem nonmatching_iff_separator (q : Interface n b) (selected : Finset (Fin n)) :
    ¬ NetworkMatchingAt q selected ↔
      ∃ rows reserve, HallRegion q selected rows reserve := by
  classical
  rw [matching_iff_no_hall_region]
  simp only [not_forall, not_not]

/-- The Boolean boundary learned from a deficient fixed pair.  Either one row
ceases to demand a resource, or an available incidence escapes the reserve. -/
def cutValue (q : Interface n b) (selected : Finset (Fin n))
    (rows : Finset (Fin b)) (reserve : Finset (Fin n)) : Bool :=
  (List.finRange b).any (fun i => decide (i ∈ rows) && !(demandValue q selected i)) ||
    (List.finRange b).any (fun i => decide (i ∈ rows) &&
      (List.finRange n).any (fun j => decide (j ∉ reserve) && incidenceValue q selected i j))

theorem cutValue_exact (q : Interface n b) (selected : Finset (Fin n))
    (rows : Finset (Fin b)) (reserve : Finset (Fin n)) :
    cutValue q selected rows reserve = true ↔
      (∃ i ∈ rows, demandValue q selected i = false) ∨
        ∃ i ∈ rows, ∃ j ∉ reserve, incidenceValue q selected i j = true := by
  simp [cutValue]

theorem cutValue_false_iff_region (q : Interface n b) (selected : Finset (Fin n))
    (rows : Finset (Fin b)) (reserve : Finset (Fin n)) (hlt : reserve.card < rows.card) :
    cutValue q selected rows reserve = false ↔ HallRegion q selected rows reserve := by
  classical
  have hbool (v : Bool) : v = false ↔ ¬ v = true := by cases v <;> simp
  rw [hbool, cutValue_exact]
  constructor
  · intro h
    refine ⟨?_, ?_, hlt⟩
    · intro i hi
      cases he : demandValue q selected i with
      | false => exact False.elim (h (Or.inl ⟨i, hi, he⟩))
      | true => rfl
    · intro j hj
      by_contra hnot
      obtain ⟨i, hi, hav⟩ := (mem_neighbors q selected rows j).mp hj
      exact h (Or.inr ⟨i, hi, j, hnot, hav⟩)
  · rintro ⟨hd, hr, _⟩ (h | h)
    · obtain ⟨i, hi, hf⟩ := h
      have ht := hd i hi
      simp [ht] at hf
    · obtain ⟨i, hi, j, hj, hav⟩ := h
      exact hj (hr ((mem_neighbors q selected rows j).mpr ⟨i, hi, hav⟩))

theorem matching_satisfies_cut (q : Interface n b) (selected : Finset (Fin n))
    (rows : Finset (Fin b)) (reserve : Finset (Fin n))
    (hlt : reserve.card < rows.card) (hm : NetworkMatchingAt q selected) :
    cutValue q selected rows reserve = true := by
  cases hc : cutValue q selected rows reserve with
  | true => rfl
  | false =>
      exact False.elim (matching_forbids_region q selected rows reserve hm
        ((cutValue_false_iff_region q selected rows reserve hlt).mp hc))

def allCuts (n b : Nat) : Finset (Finset (Fin b) × Finset (Fin n)) :=
  Finset.univ.filter (fun cut => cut.2.card < cut.1.card)

theorem mem_allCuts (rows : Finset (Fin b)) (reserve : Finset (Fin n)) :
    (rows, reserve) ∈ allCuts n b ↔ reserve.card < rows.card := by
  simp [allCuts]

def SatisfiesAllCuts (q : Interface n b) (selected : Finset (Fin n)) : Prop :=
  ∀ cut ∈ allCuts n b, cutValue q selected cut.1 cut.2 = true

theorem matching_iff_all_cuts (q : Interface n b) (selected : Finset (Fin n)) :
    NetworkMatchingAt q selected ↔ SatisfiesAllCuts q selected := by
  constructor
  · intro hm cut hc
    exact matching_satisfies_cut q selected cut.1 cut.2 ((mem_allCuts _ _).mp hc) hm
  · intro hc
    apply (matching_iff_no_hall_region q selected).mpr
    intro rows reserve hr
    have ht := hc (rows, reserve) ((mem_allCuts rows reserve).mpr hr.2.2)
    have hf := (cutValue_false_iff_region q selected rows reserve hr.2.2).mpr hr
    simp [ht] at hf

theorem allCuts_card_bound : (allCuts n b).card ≤ 2 ^ (b + n) := by
  have h := Finset.card_le_univ (allCuts n b)
  simpa [Fintype.card_prod, Fintype.card_finset, pow_add] using h

theorem separator_size_bound (rows : Finset (Fin b)) (reserve : Finset (Fin n)) :
    rows.card + reserve.card ≤ b + n := by
  have hr : rows.card ≤ b := by simpa using Finset.card_le_univ rows
  have hc : reserve.card ≤ n := by simpa using Finset.card_le_univ reserve
  omega

theorem pinned_source_iff_all_cuts (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (ho : Owners blocks)
    (hl : Loopless edges) (hc : OutsidePartition edges deleted label) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted selected w) ↔
      safeValue (compile blocks edges deleted label) selected = true ∧
        SatisfiesAllCuts (compile blocks edges deleted label) selected := by
  rw [conditioned_symbolic_exact blocks edges deleted selected label ht ho hl hc,
    matching_iff_network blocks edges deleted selected label ht,
    matching_iff_all_cuts]

theorem source_iff_exists_all_cuts (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n))
    (label : Fin n → Fin n) (ho : Owners blocks) (hl : Loopless edges)
    (hc : OutsidePartition edges deleted label) :
    Satisfiable (source blocks edges) ↔
      ∃ selected, selected ⊆ deleted ∧
        safeValue (compile blocks edges deleted label) selected = true ∧
        SatisfiesAllCuts (compile blocks edges deleted label) selected := by
  rw [source_iff_conditional_network blocks edges deleted label ho hl hc]
  simp only [matching_iff_all_cuts]

theorem hall_region_excludes_pinned_model (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (ho : Owners blocks)
    (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (rows : Finset (Fin b)) (reserve : Finset (Fin n))
    (hr : HallRegion (compile blocks edges deleted label) selected rows reserve) :
    ¬ ∃ w, Sat w (source blocks edges) ∧ Pins deleted selected w := by
  intro hw
  have hm := (conditioned_symbolic_exact blocks edges deleted selected label ht ho hl hc).mp hw
  exact matching_forbids_region _ selected rows reserve
    ((matching_iff_network blocks edges deleted selected label ht).mp hm.2) hr

/-- Learned conditions are conjoined to the complete model relation.  An
arbitrary goal remains on the same witness, including goals on pinned atoms. -/
theorem learned_cut_preserves_goal_models (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (ho : Owners blocks)
    (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (rows : Finset (Fin b)) (reserve : Finset (Fin n)) (hlt : reserve.card < rows.card)
    (goal : (Fin n → Bool) → Prop) (w : Fin n → Bool) :
    (Sat w (source blocks edges) ∧ Pins deleted selected w ∧ goal w) ↔
      Sat w (source blocks edges) ∧ Pins deleted selected w ∧ goal w ∧
        cutValue (compile blocks edges deleted label) selected rows reserve = true := by
  constructor
  · rintro ⟨hw, hp, hg⟩
    have hm := (conditioned_symbolic_exact blocks edges deleted selected label ht ho hl hc).mp
      ⟨w, hw, hp⟩
    exact ⟨hw, hp, hg, matching_satisfies_cut _ selected rows reserve hlt
      ((matching_iff_network blocks edges deleted selected label ht).mp hm.2)⟩
  · exact fun h => ⟨h.1, h.2.1, h.2.2.1⟩

end CompatibilityPush.SymbolicHall
