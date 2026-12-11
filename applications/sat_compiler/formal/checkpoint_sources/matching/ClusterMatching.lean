import TransversalBlocking
import ColoringStall

/-!
# Source-acquired exclusion clusters and exact matching compatibility

An exclusion component is acquired from the actual negative clauses by the
existing materialized representative-table program. A finite checker verifies
that every component is a clique and every atom has at most one positive-block
owner. On accepted sources, SAT is exactly a block-to-component matching.
The semantic equivalence is a witness theorem, not a model-count identity.
-/

namespace CompatibilityPush.ClusterMatching

open PvsNP.CNF UniversalPush
open TransversalBlocking

variable {n b : Nat}

def Adjacent (edges : List (Fin n × Fin n)) (u v : Fin n) : Prop :=
  (u, v) ∈ edges ∨ (v, u) ∈ edges

instance (edges : List (Fin n × Fin n)) (u v : Fin n) :
    Decidable (Adjacent edges u v) := inferInstanceAs
      (Decidable ((u, v) ∈ edges ∨ (v, u) ∈ edges))

def edgeTest (edges : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  decide (Adjacent edges u v)

def components (edges : List (Fin n × Fin n)) : FiniteEqualityTable.Run n :=
  FiniteEqualityTable.run (edgeTest edges)

def representative (edges : List (Fin n × Fin n)) : Fin n → Fin n :=
  (components edges).table.get

theorem representative_identifies (edges : List (Fin n × Fin n))
    (u v : Fin n) (h : Adjacent edges u v) :
    representative edges u = representative edges v := by
  unfold representative components
  rw [FiniteEqualityTable.run_spec]
  exact FiniteEqualityMerge.representatives_identify _ u v
    (by simp only [edgeTest, decide_eq_true_eq]; exact h)

def Owners (blocks : Fin b → List (Fin n)) : Prop :=
  ∀ i j v, v ∈ blocks i → v ∈ blocks j → i = j

instance (blocks : Fin b → List (Fin n)) : Decidable (Owners blocks) :=
  inferInstanceAs (Decidable (∀ i j v, v ∈ blocks i → v ∈ blocks j → i = j))

def CliqueComplete (edges : List (Fin n × Fin n)) (rep : Fin n → Fin n) : Prop :=
  ∀ u v, u ≠ v → rep u = rep v → Adjacent edges u v

instance (edges : List (Fin n × Fin n)) (rep : Fin n → Fin n) :
    Decidable (CliqueComplete edges rep) :=
  inferInstanceAs (Decidable (∀ u v, u ≠ v → rep u = rep v → Adjacent edges u v))

def looplessCheck (edges : List (Fin n × Fin n)) : Bool :=
  edges.all (fun e => e.1 != e.2)

theorem looplessCheck_spec (edges : List (Fin n × Fin n)) :
    looplessCheck edges = true ↔ Loopless edges := by
  simp [looplessCheck, Loopless, List.all_eq_true]

/-- The returned table is computed from source edges; no component oracle is
an input. Singleton components, including unused isolated atoms, are allowed. -/
def acquire (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n)) :
    Option (Vector (Fin n) n) :=
  let table := (components edges).table
  if decide (Owners blocks) && looplessCheck edges &&
      decide (CliqueComplete edges table.get)
  then some table else none

def SourceCertificate (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (rep : Fin n → Fin n) : Prop :=
  Owners blocks ∧ Loopless edges ∧
  (∀ e ∈ edges, rep e.1 = rep e.2) ∧ CliqueComplete edges rep

theorem acquire_sound (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (table : Vector (Fin n) n)
    (h : acquire blocks edges = some table) :
    SourceCertificate blocks edges table.get := by
  unfold acquire at h
  dsimp only at h
  split_ifs at h with hc
  · cases Option.some.inj h
    have hc' : Owners blocks ∧ Loopless edges ∧
        CliqueComplete edges (components edges).table.get := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq, looplessCheck_spec, and_assoc] using hc
    refine ⟨hc'.1, hc'.2.1, ?_, hc'.2.2⟩
    intro e he
    exact representative_identifies edges e.1 e.2 (Or.inl he)
theorem acquire_success_iff (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) :
    (acquire blocks edges).isSome = true ↔
      Owners blocks ∧ Loopless edges ∧ CliqueComplete edges (representative edges) := by
  simp [acquire, representative, Bool.and_eq_true, looplessCheck_spec, and_assoc]

def source (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n)) : Formula (Fin n) :=
  formula (List.ofFn blocks) edges

def Selection (blocks : Fin b → List (Fin n)) (rep : Fin n → Fin n)
    (pick : Fin b → Fin n) : Prop :=
  (∀ i, pick i ∈ blocks i) ∧ Function.Injective (fun i => rep (pick i))

def assignment (pick : Fin b → Fin n) : Fin n → Bool :=
  fun v => decide (∃ i, pick i = v)

theorem assignment_selected (pick : Fin b → Fin n) (i : Fin b) :
    assignment pick (pick i) = true := by
  simp [assignment]

theorem positive_sat_iff (w : Fin n → Bool) (block : List (Fin n)) :
    Clause.Sat w (positive block) ↔ ∃ v ∈ block, w v = true := by
  constructor
  · rintro ⟨l, hl, hs⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    exact ⟨v, hv, hs⟩
  · rintro ⟨v, hv, hs⟩
    exact ⟨.pos v, List.mem_map_of_mem hv, hs⟩

theorem edge_sat_iff (w : Fin n → Bool) (u v : Fin n) :
    Clause.Sat w (edgeClause u v) ↔ ¬ (w u = true ∧ w v = true) := by
  cases hu : w u <;> cases hv : w v <;> simp [edgeClause, Literal.Sat, hu, hv]

theorem selection_satisfies (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (rep : Fin n → Fin n)
    (hsource : SourceCertificate blocks edges rep) (pick : Fin b → Fin n)
    (hselection : Selection blocks rep pick) : Sat (assignment pick) (source blocks edges) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨block, hb, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact (positive_sat_iff _ _).mpr ⟨pick i, hselection.1 i, assignment_selected pick i⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    apply (edge_sat_iff _ _ _).mpr
    rintro ⟨ha, hb⟩
    obtain ⟨i, hi⟩ := of_decide_eq_true ha
    obtain ⟨j, hj⟩ := of_decide_eq_true hb
    have hij : i = j := hselection.2 (by
      change rep (pick i) = rep (pick j)
      rw [hi, hj]
      exact hsource.2.2.1 e he)
    exact hsource.2.1 e he (hi.symm.trans (hij ▸ hj))

theorem source_block_true (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (w : Fin n → Bool)
    (hw : Sat w (source blocks edges)) (i : Fin b) :
    ∃ v ∈ blocks i, w v = true := by
  apply (positive_sat_iff _ _).mp
  exact hw _ (positive_mem _ _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

theorem adjacent_not_both (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (w : Fin n → Bool)
    (hw : Sat w (source blocks edges)) (u v : Fin n)
    (huv : Adjacent edges u v) : ¬ (w u = true ∧ w v = true) := by
  rcases huv with h | h
  · exact (edge_sat_iff _ _ _).mp (hw _ (edge_mem _ _ _ h))
  · intro hboth
    exact (edge_sat_iff _ _ _).mp (hw _ (edge_mem _ _ _ h)) hboth.symm

/-- Every satisfying assignment supplies an actual atom per block. Distinct
blocks must use distinct acquired components; ownership is essential here. -/
theorem model_has_selection (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (rep : Fin n → Fin n)
    (hsource : SourceCertificate blocks edges rep) (w : Fin n → Bool)
    (hw : Sat w (source blocks edges)) : ∃ pick, Selection blocks rep pick := by
  classical
  choose pick hp ht using source_block_true blocks edges w hw
  refine ⟨pick, hp, ?_⟩
  intro i j heq
  by_cases hv : pick i = pick j
  · exact hsource.1 i j (pick i) (hp i) (hv ▸ hp j)
  · exact False.elim (adjacent_not_both blocks edges w hw _ _
      (hsource.2.2.2 _ _ hv heq) ⟨ht i, ht j⟩)

theorem satisfiable_iff_selection (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (rep : Fin n → Fin n)
    (hsource : SourceCertificate blocks edges rep) :
    Satisfiable (source blocks edges) ↔ ∃ pick, Selection blocks rep pick := by
  constructor
  · rintro ⟨w, hw⟩
    exact model_has_selection blocks edges rep hsource w hw
  · rintro ⟨pick, hp⟩
    exact ⟨assignment pick, selection_satisfies blocks edges rep hsource pick hp⟩

def resources (blocks : Fin b → List (Fin n)) (rep : Fin n → Fin n)
    (i : Fin b) : Finset (Fin n) := (blocks i).toFinset.image rep

def neighbors (blocks : Fin b → List (Fin n)) (rep : Fin n → Fin n)
    (demand : Finset (Fin b)) : Finset (Fin n) := demand.biUnion (resources blocks rep)

theorem selection_hall (blocks : Fin b → List (Fin n)) (rep : Fin n → Fin n)
    (pick : Fin b → Fin n) (hp : Selection blocks rep pick) (demand : Finset (Fin b)) :
    demand.card ≤ (neighbors blocks rep demand).card := by
  apply Finset.card_le_card_of_injOn (fun i => rep (pick i))
  · intro i hi
    exact Finset.mem_biUnion.mpr ⟨i, hi,
      Finset.mem_image.mpr ⟨pick i, by simpa using hp.1 i, rfl⟩⟩
  · intro i _ j _ heq
    exact hp.2 heq

theorem hall_cut_unsatisfiable (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (rep : Fin n → Fin n)
    (hsource : SourceCertificate blocks edges rep) (demand : Finset (Fin b))
    (hcut : (neighbors blocks rep demand).card < demand.card) :
    ¬ Satisfiable (source blocks edges) := by
  intro hs
  obtain ⟨pick, hp⟩ := (satisfiable_iff_selection blocks edges rep hsource).mp hs
  have hh := selection_hall blocks rep pick hp demand
  omega

theorem acquired_satisfiable_iff (blocks : Fin b → List (Fin n))
    (edges : List (Fin n × Fin n)) (table : Vector (Fin n) n)
    (h : acquire blocks edges = some table) :
    Satisfiable (source blocks edges) ↔ ∃ pick, Selection blocks table.get pick :=
  satisfiable_iff_selection blocks edges table.get (acquire_sound blocks edges table h)

/-- Source component acquisition uses the existing counted table program. These
are table-entry counts; the finite source-list checks have their own costs. -/
theorem component_acquisition_counts (edges : List (Fin n × Fin n)) :
    (components edges).pairsVisited = n * n ∧
    (components edges).entriesWritten ≤ n * n * n ∧
    (components edges).representativeReads ≤ n * n * (n + 2) :=
  ⟨FiniteEqualityTable.run_pairs _, FiniteEqualityTable.run_entries _,
    FiniteEqualityTable.run_reads _⟩

end CompatibilityPush.ClusterMatching
