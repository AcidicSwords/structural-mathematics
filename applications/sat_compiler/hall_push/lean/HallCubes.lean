import SymbolicHall

/-!
# Source-checked Hall cubes and ordinary learned clauses

A blocker set is accepted only when it hits the parameter neighborhood of
every source candidate that could escape the Hall reserve.  This certificate
turns a Hall region into an ordinary Boolean clause.  Every failed parameter
has such a certificate (using all of its true pins), while any smaller checked
blocker set is equally lawful.  No minimum-hitting-set oracle is assumed.
-/

namespace CompatibilityPush.HallCubes

open PvsNP.CNF UniversalPush UniversalPush.TransversalBlocking
open CompatibilityPush.ClusterMatching CompatibilityPush.ConditionedMatching
open CompatibilityPush.SymbolicMatching CompatibilityPush.SymbolicHall

variable {n b : Nat}

def demandPins (blocks : Fin b → List (Fin n)) (deleted : Finset (Fin n))
    (rows : Finset (Fin b)) : Finset (Fin n) :=
  rows.biUnion (fun i => (blocks i).toFinset ∩ deleted)

theorem mem_demandPins (blocks : Fin b → List (Fin n)) (deleted : Finset (Fin n))
    (rows : Finset (Fin b)) (v : Fin n) :
    v ∈ demandPins blocks deleted rows ↔ ∃ i ∈ rows, v ∈ blocks i ∧ v ∈ deleted := by
  simp [demandPins]

theorem demandPins_subset (blocks : Fin b → List (Fin n)) (deleted : Finset (Fin n))
    (rows : Finset (Fin b)) : demandPins blocks deleted rows ⊆ deleted := by
  intro v hv
  obtain ⟨_, _, _, hd⟩ := (mem_demandPins blocks deleted rows v).mp hv
  exact hd

def CoversOutside (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) (rows : Finset (Fin b))
    (reserve blocking : Finset (Fin n)) : Prop :=
  ∀ i ∈ rows, ∀ v ∈ blocks i, v ∉ deleted → label v ∉ reserve →
    ∃ u ∈ blocking, Adjacent edges u v

def CubeCertificate (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) (rows : Finset (Fin b))
    (reserve blocking : Finset (Fin n)) : Prop :=
  reserve.card < rows.card ∧ blocking ⊆ deleted ∧
    CoversOutside blocks edges deleted label rows reserve blocking

instance (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) (rows : Finset (Fin b))
    (reserve blocking : Finset (Fin n)) :
    Decidable (CubeCertificate blocks edges deleted label rows reserve blocking) := by
  unfold CubeCertificate CoversOutside
  infer_instance

/-- An executable check over the source lists and the proposed finite sets. -/
def checkCube (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) (rows : Finset (Fin b))
    (reserve blocking : Finset (Fin n)) : Bool :=
  decide (CubeCertificate blocks edges deleted label rows reserve blocking)

theorem checkCube_exact (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) (rows : Finset (Fin b))
    (reserve blocking : Finset (Fin n)) :
    checkCube blocks edges deleted label rows reserve blocking = true ↔
      CubeCertificate blocks edges deleted label rows reserve blocking := by
  simp only [checkCube, decide_eq_true_eq]

def CubeRegion (positive blocking selected : Finset (Fin n)) : Prop :=
  (∀ v ∈ positive, v ∉ selected) ∧ blocking ⊆ selected

def clauseValue (positive blocking selected : Finset (Fin n)) : Bool :=
  (List.finRange n).any (fun v => decide (v ∈ positive) && decide (v ∈ selected)) ||
    (List.finRange n).any (fun v => decide (v ∈ blocking) && decide (v ∉ selected))

theorem clauseValue_exact (positive blocking selected : Finset (Fin n)) :
    clauseValue positive blocking selected = true ↔
      (∃ v ∈ positive, v ∈ selected) ∨ ∃ v ∈ blocking, v ∉ selected := by
  simp [clauseValue]

theorem clauseValue_false_iff_region (positive blocking selected : Finset (Fin n)) :
    clauseValue positive blocking selected = false ↔ CubeRegion positive blocking selected := by
  classical
  have hbool (v : Bool) : v = false ↔ ¬ v = true := by cases v <;> simp
  rw [hbool, clauseValue_exact]
  simp only [CubeRegion, not_or, not_exists, not_and, not_not, Finset.subset_iff]

theorem cube_forces_hall_region (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (rows : Finset (Fin b))
    (reserve blocking : Finset (Fin n))
    (hcert : CubeCertificate blocks edges deleted label rows reserve blocking)
    (hr : CubeRegion (demandPins blocks deleted rows) blocking selected) :
    HallRegion (compile blocks edges deleted label) selected rows reserve := by
  refine ⟨?_, ?_, hcert.1⟩
  · intro i hi
    apply (demandValue_exact blocks edges deleted selected label ht i).mpr
    rintro ⟨v, hv, hs⟩
    exact hr.1 v ((mem_demandPins blocks deleted rows v).mpr ⟨i, hi, hv, ht hs⟩) hs
  · intro j hj
    obtain ⟨i, hi, hav⟩ := (SymbolicHall.mem_neighbors _ selected rows j).mp hj
    obtain ⟨v, hv, hlabel, ha⟩ :=
      (incidenceValue_exact blocks edges deleted selected label ht i j).mp hav
    by_contra hnot
    obtain ⟨u, hu, hadj⟩ := hcert.2.2 i hi v hv ha.1 (by simpa only [hlabel] using hnot)
    exact ha.2 u (hr.2 hu) hadj

theorem matching_satisfies_cube_clause (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (rows : Finset (Fin b))
    (reserve blocking : Finset (Fin n))
    (hcert : CubeCertificate blocks edges deleted label rows reserve blocking)
    (hm : NetworkMatchingAt (compile blocks edges deleted label) selected) :
    clauseValue (demandPins blocks deleted rows) blocking selected = true := by
  cases he : clauseValue (demandPins blocks deleted rows) blocking selected with
  | true => rfl
  | false =>
      exact False.elim (matching_forbids_region _ selected rows reserve hm
        (cube_forces_hall_region blocks edges deleted selected label ht rows reserve blocking hcert
          ((clauseValue_false_iff_region _ blocking selected).mp he)))

/-- Every Hall rejection has a clause certificate falsified by the current
parameters.  Taking all selected pins avoids any hitting-set search premise. -/
theorem hall_region_has_cube (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (rows : Finset (Fin b))
    (reserve : Finset (Fin n))
    (hr : HallRegion (compile blocks edges deleted label) selected rows reserve) :
    CubeCertificate blocks edges deleted label rows reserve selected ∧
      clauseValue (demandPins blocks deleted rows) selected selected = false := by
  classical
  constructor
  · refine ⟨hr.2.2, ht, ?_⟩
    intro i hi v hv hout hlabel
    by_contra hnone
    apply hlabel
    apply hr.2.1
    apply (SymbolicHall.mem_neighbors _ selected rows (label v)).mpr
    refine ⟨i, hi, (incidenceValue_exact blocks edges deleted selected label ht i (label v)).mpr
      ⟨v, hv, rfl, hout, ?_⟩⟩
    intro u hu hadj
    exact hnone ⟨u, hu, hadj⟩
  · apply (clauseValue_false_iff_region _ selected selected).mpr
    refine ⟨?_, Finset.Subset.refl _⟩
    intro v hv hs
    obtain ⟨i, hi, hblock, _⟩ := (mem_demandPins blocks deleted rows v).mp hv
    have hd := (demandValue_exact blocks edges deleted selected label ht i).mp (hr.1 i hi)
    exact hd ⟨v, hblock, hs⟩

theorem nonmatching_has_violated_cube (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted)
    (hm : ¬ NetworkMatchingAt (compile blocks edges deleted label) selected) :
    ∃ rows reserve blocking,
      CubeCertificate blocks edges deleted label rows reserve blocking ∧
        clauseValue (demandPins blocks deleted rows) blocking selected = false := by
  obtain ⟨rows, reserve, hr⟩ := (nonmatching_iff_separator _ selected).mp hm
  exact ⟨rows, reserve, selected,
    hall_region_has_cube blocks edges deleted selected label ht rows reserve hr⟩

/-- Shrinking the blocker set is sound whenever coverage is rechecked.  No
minimality or optimization claim is needed. -/
theorem rechecked_blockers_give_sound_clause (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (rows : Finset (Fin b))
    (reserve blocking : Finset (Fin n))
    (hlt : reserve.card < rows.card) (hb : blocking ⊆ deleted)
    (hcover : CoversOutside blocks edges deleted label rows reserve blocking)
    (hm : NetworkMatchingAt (compile blocks edges deleted label) selected) :
    clauseValue (demandPins blocks deleted rows) blocking selected = true :=
  matching_satisfies_cube_clause blocks edges deleted selected label ht rows reserve blocking
    ⟨hlt, hb, hcover⟩ hm

def allSourceCubes (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (deleted : Finset (Fin n)) (label : Fin n → Fin n) :
    Finset (Finset (Fin b) × Finset (Fin n) × Finset (Fin n)) :=
  Finset.univ.filter (fun c => CubeCertificate blocks edges deleted label c.1 c.2.1 c.2.2)

theorem mem_allSourceCubes (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n)) (label : Fin n → Fin n)
    (rows : Finset (Fin b)) (reserve blocking : Finset (Fin n)) :
    (rows, reserve, blocking) ∈ allSourceCubes blocks edges deleted label ↔
      CubeCertificate blocks edges deleted label rows reserve blocking := by
  simp [allSourceCubes]

def SatisfiesSourceCubes (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) : Prop :=
  ∀ c ∈ allSourceCubes blocks edges deleted label,
    clauseValue (demandPins blocks deleted c.1) c.2.2 selected = true

theorem matching_iff_all_source_cubes (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) :
    NetworkMatchingAt (compile blocks edges deleted label) selected ↔
      SatisfiesSourceCubes blocks edges deleted selected label := by
  classical
  constructor
  · intro hm c hc
    exact matching_satisfies_cube_clause blocks edges deleted selected label ht c.1 c.2.1 c.2.2
      ((mem_allSourceCubes blocks edges deleted label _ _ _).mp hc) hm
  · intro hall
    by_contra hm
    obtain ⟨rows, reserve, blocking, hcert, hfalse⟩ :=
      nonmatching_has_violated_cube blocks edges deleted selected label ht hm
    have htrue := hall (rows, reserve, blocking)
      ((mem_allSourceCubes blocks edges deleted label rows reserve blocking).mpr hcert)
    simp [htrue] at hfalse

theorem allSourceCubes_card_bound (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n)) (label : Fin n → Fin n) :
    (allSourceCubes blocks edges deleted label).card ≤ 2 ^ (b + 2 * n) := by
  have h := Finset.card_le_univ (allSourceCubes blocks edges deleted label)
  simpa [Fintype.card_prod, Fintype.card_finset, pow_add, Nat.two_mul] using h

theorem falsified_clause_disjoint (positive blocking selected : Finset (Fin n))
    (hf : clauseValue positive blocking selected = false) : Disjoint positive blocking := by
  have hr := (clauseValue_false_iff_region positive blocking selected).mp hf
  apply Finset.disjoint_left.mpr
  intro v hp hb
  exact hr.1 v hp (hr.2 hb)

theorem falsified_clause_width_bound (positive blocking selected deleted : Finset (Fin n))
    (hp : positive ⊆ deleted) (hb : blocking ⊆ deleted)
    (hf : clauseValue positive blocking selected = false) :
    positive.card + blocking.card ≤ deleted.card := by
  rw [← Finset.card_union_of_disjoint (falsified_clause_disjoint positive blocking selected hf)]
  exact Finset.card_le_card (Finset.union_subset hp hb)

theorem pinned_source_iff_all_cube_clauses (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (ho : Owners blocks)
    (hl : Loopless edges) (hc : OutsidePartition edges deleted label) :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted selected w) ↔
      safeValue (compile blocks edges deleted label) selected = true ∧
        SatisfiesSourceCubes blocks edges deleted selected label := by
  rw [conditioned_symbolic_exact blocks edges deleted selected label ht ho hl hc,
    matching_iff_network blocks edges deleted selected label ht,
    matching_iff_all_source_cubes blocks edges deleted selected label ht]

theorem source_iff_exists_all_cube_clauses (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n))
    (label : Fin n → Fin n) (ho : Owners blocks) (hl : Loopless edges)
    (hc : OutsidePartition edges deleted label) :
    Satisfiable (source blocks edges) ↔
      ∃ selected, selected ⊆ deleted ∧
        safeValue (compile blocks edges deleted label) selected = true ∧
        SatisfiesSourceCubes blocks edges deleted selected label := by
  rw [source_iff_conditional_network blocks edges deleted label ho hl hc]
  constructor
  · rintro ⟨selected, ht, hs, hm⟩
    exact ⟨selected, ht, hs,
      (matching_iff_all_source_cubes blocks edges deleted selected label ht).mp hm⟩
  · rintro ⟨selected, ht, hs, hm⟩
    exact ⟨selected, ht, hs,
      (matching_iff_all_source_cubes blocks edges deleted selected label ht).mpr hm⟩

/-- An accepted source certificate is a global Boolean consequence, not merely
a rejection of the parameter assignment that produced it. -/
theorem source_model_satisfies_checked_clause (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted : Finset (Fin n))
    (label : Fin n → Fin n) (ho : Owners blocks)
    (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (rows : Finset (Fin b)) (reserve blocking : Finset (Fin n))
    (hcheck : checkCube blocks edges deleted label rows reserve blocking = true)
    (w : Fin n → Bool) (hw : Sat w (source blocks edges)) :
    clauseValue (demandPins blocks deleted rows) blocking (selectedOf deleted w) = true := by
  let selected := selectedOf deleted w
  have ht : selected ⊆ deleted := selectedOf_subset deleted w
  have hm := (conditioned_symbolic_exact blocks edges deleted selected label ht ho hl hc).mp
    ⟨w, hw, selectedOf_pins deleted w⟩
  exact matching_satisfies_cube_clause blocks edges deleted selected label ht rows reserve blocking
    ((checkCube_exact blocks edges deleted label rows reserve blocking).mp hcheck)
    ((matching_iff_network blocks edges deleted selected label ht).mp hm.2)

theorem cube_clause_preserves_goal_models (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (deleted selected : Finset (Fin n))
    (label : Fin n → Fin n) (ht : selected ⊆ deleted) (ho : Owners blocks)
    (hl : Loopless edges) (hc : OutsidePartition edges deleted label)
    (rows : Finset (Fin b)) (reserve blocking : Finset (Fin n))
    (hcert : CubeCertificate blocks edges deleted label rows reserve blocking)
    (goal : (Fin n → Bool) → Prop) (w : Fin n → Bool) :
    (Sat w (source blocks edges) ∧ Pins deleted selected w ∧ goal w) ↔
      Sat w (source blocks edges) ∧ Pins deleted selected w ∧ goal w ∧
        clauseValue (demandPins blocks deleted rows) blocking selected = true := by
  constructor
  · rintro ⟨hw, hp, hg⟩
    have hm := (conditioned_symbolic_exact blocks edges deleted selected label ht ho hl hc).mp
      ⟨w, hw, hp⟩
    exact ⟨hw, hp, hg, matching_satisfies_cube_clause blocks edges deleted selected label ht
      rows reserve blocking hcert ((matching_iff_network blocks edges deleted selected label ht).mp hm.2)⟩
  · exact fun h => ⟨h.1, h.2.1, h.2.2.1⟩

end CompatibilityPush.HallCubes
