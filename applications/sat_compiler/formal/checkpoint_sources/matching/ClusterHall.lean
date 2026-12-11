import ClusterReader
import HallFinite

/-!
# Complete certificate alternatives for an acquired cluster source

Finite Hall's theorem supplies a matching or a deficient set for every accepted
source, including an empty positive block.  This is certificate existence and
readout completeness.  It does not assign polynomial cost to searching by the
finite quantifiers in this proof.  An augmenting-path implementation must carry
its own correctness and operation accounting.
-/

namespace CompatibilityPush.ClusterMatching

open PvsNP.CNF UniversalPush

variable {n b : Nat}

theorem selection_iff_hall
    (blocks : Fin b → List (Fin n)) (rep : Fin n → Fin n) :
    (∃ pick, Selection blocks rep pick) ↔
      ∀ demand, demand.card ≤ (neighbors blocks rep demand).card := by
  constructor
  · rintro ⟨pick, hp⟩ demand
    exact selection_hall blocks rep pick hp demand
  · intro hh
    obtain ⟨route, hinj, hmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' (resources blocks rep)).mp hh
    have hvertex : ∀ i, ∃ v ∈ blocks i, rep v = route i := by
      intro i
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (hmem i)
      exact ⟨v, by simpa using hv, he⟩
    choose pick hblock hrep using hvertex
    refine ⟨pick, hblock, ?_⟩
    intro i j he
    exact hinj ((hrep i).symm.trans (he.trans (hrep j)))

theorem matching_or_hall_cut
    (blocks : Fin b → List (Fin n)) (rep : Fin n → Fin n) :
    (∃ pick, Selection blocks rep pick) ∨
      ∃ demand, (neighbors blocks rep demand).card < demand.card := by
  classical
  by_cases hp : ∃ pick, Selection blocks rep pick
  · exact Or.inl hp
  · right
    have hh : ¬ ∀ demand, demand.card ≤ (neighbors blocks rep demand).card :=
      fun hall => hp ((selection_iff_hall blocks rep).mpr hall)
    obtain ⟨demand, hd⟩ := not_forall.mp hh
    exact ⟨demand, Nat.lt_of_not_ge hd⟩

theorem acquired_unsat_iff_hall_cut
    (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (table : Vector (Fin n) n) (ha : acquire blocks edges = some table) :
    (¬ Satisfiable (source blocks edges)) ↔
      ∃ demand, (neighbors blocks table.get demand).card < demand.card := by
  constructor
  · intro hu
    rcases matching_or_hall_cut blocks table.get with hm | hc
    · exact False.elim (hu ((acquired_satisfiable_iff blocks edges table ha).mpr hm))
    · exact hc
  · rintro ⟨demand, hd⟩
    exact hall_cut_unsatisfiable blocks edges table.get (acquire_sound blocks edges table ha)
      demand hd

theorem matching_certificate_reads
    (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (table : Vector (Fin n) n) (ha : acquire blocks edges = some table)
    (pick : Fin b → Fin n) (hp : Selection blocks table.get pick) :
    readCertificate blocks edges (.matching (Vector.ofFn pick)) =
      .witness (Vector.ofFn (assignment pick)) := by
  have hv : (Vector.ofFn pick).get = pick := by
    funext i
    exact FiniteEqualityTable.vector_ofFn_get _ i
  simp [readCertificate, ha, hv, hp]

theorem hall_certificate_reads
    (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (table : Vector (Fin n) n) (ha : acquire blocks edges = some table)
    (demand : Finset (Fin b))
    (hd : (neighbors blocks table.get demand).card < demand.card) :
    readCertificate blocks edges (.hallCut demand) = .unsatisfiable := by
  simp [readCertificate, ha, hd]

theorem acquired_certificate_complete
    (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (table : Vector (Fin n) n) (ha : acquire blocks edges = some table) :
    ∃ cert, readCertificate blocks edges cert ≠ .unsupported := by
  classical
  rcases matching_or_hall_cut blocks table.get with ⟨pick, hp⟩ | ⟨demand, hd⟩
  · exact ⟨.matching (Vector.ofFn pick), by rw [matching_certificate_reads _ _ _ ha _ hp]; intro h; cases h⟩
  · exact ⟨.hallCut demand, by rw [hall_certificate_reads _ _ _ ha _ hd]; intro h; cases h⟩

theorem acquired_sat_has_checked_witness
    (blocks : Fin b → List (Fin n)) (edges : List (Fin n × Fin n))
    (table : Vector (Fin n) n) (ha : acquire blocks edges = some table)
    (hs : Satisfiable (source blocks edges)) :
    ∃ pick : Vector (Fin n) b, ∃ values,
      readCertificate blocks edges (.matching pick) = .witness values ∧
      Sat values.get (source blocks edges) := by
  obtain ⟨pick, hp⟩ := (acquired_satisfiable_iff blocks edges table ha).mp hs
  let cert : Certificate n b := .matching (Vector.ofFn pick)
  have hr := matching_certificate_reads blocks edges table ha pick hp
  refine ⟨Vector.ofFn pick, Vector.ofFn (assignment pick), hr, ?_⟩
  have hsound := readCertificate_sound blocks edges cert
  change Outcome.Sound (source blocks edges)
    (readCertificate blocks edges (.matching (Vector.ofFn pick))) at hsound
  rw [hr] at hsound
  exact hsound

end CompatibilityPush.ClusterMatching
