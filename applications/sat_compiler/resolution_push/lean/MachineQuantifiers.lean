import SATFormal

/-!
# The exact relation target and the order of machine quantifiers

This file exposes Cook's relation definition directly at physical machine
clocks. The checker decides its whole encoded-pair language. Certificate
lengths have the exact bound `word.length ^ k`. The solver machine and its
clock exponent are chosen before the universal input quantifier.

The pointwise control at the end is deliberately much weaker: choosing a
different constant machine after seeing each input is possible for every
Boolean specification, with one tick of work. It cannot establish P = NP.

`PvsNP.P` and `PvsNP.NP` here use the binary input alphabet. No arbitrary
finite-alphabet coding theorem is asserted by this module.
-/

namespace Resolution.MachineQuantifiers

open PvsNP

/-- Total, correct decision at an exact physical clock, on every input. -/
def ExactClock {α : Type} (M : Machine α) (d : Nat)
    (L : Set (List α)) : Prop :=
  ∀ word, ∃ answer : Bool,
    (M.run (word.length ^ d + d) (M.start word)).state = .inr answer ∧
    (answer = true ↔ word ∈ L)

/-- The clock presentation is equivalent to the original machine class,
for every input type; it does not assume an alphabet recoding algorithm. -/
theorem mem_POver_iff_exactClock {α : Type} (L : Set (List α)) :
    L ∈ POver α ↔ ∃ (M : Machine α) (d : Nat), ExactClock M d L := by
  constructor
  · rintro ⟨M, ⟨d, halt⟩, decides⟩
    refine ⟨M, d, fun word => ?_⟩
    obtain ⟨answer, run⟩ := (M.haltsWithin_iff word _).mp (halt word)
    refine ⟨answer, run, ?_⟩
    constructor
    · intro yes
      apply (decides word).mpr
      exact ⟨word.length ^ d + d, by simpa only [yes] using run⟩
    · intro member
      obtain ⟨ticks, accepts⟩ := (decides word).mp member
      exact M.halt_result_unique _ run accepts
  · rintro ⟨M, d, correct⟩
    refine ⟨M, ⟨d, fun word => ?_⟩, fun word => ?_⟩
    · obtain ⟨answer, run, _⟩ := correct word
      exact ⟨word.length ^ d + d, Nat.le_refl _, answer, run⟩
    · obtain ⟨answer, run, truth⟩ := correct word
      constructor
      · intro member
        have yes := truth.mpr member
        exact ⟨word.length ^ d + d, by simpa only [yes] using run⟩
      · rintro ⟨ticks, accepts⟩
        exact truth.mp (M.halt_result_unique _ run accepts)

/-- The existential projection uses precisely Cook's witness bound. -/
def boundedProjection (A : CheckingAlphabet)
    (R : BinaryWord → List A.Certificate → Prop) (k : Nat) : BinaryLanguage :=
  {word | ∃ certificate,
    certificate.length ≤ word.length ^ k ∧ R word certificate}

theorem boundedProjection_mem_NP (A : CheckingAlphabet)
    (R : BinaryWord → List A.Certificate → Prop) (k : Nat)
    (checker : A.checkingLanguage R ∈ POver A.Symbol) :
    boundedProjection A R k ∈ NP :=
  ⟨A, R, checker, k, fun _ => Iff.rfl⟩

/-- Exact relation-level P = NP target. All words and certificate alphabets
are covered; the one decider and one exponent precede every input word. -/
theorem equality_iff_relation_clocks :
    PvsNP.P = PvsNP.NP ↔
      ∀ (A : CheckingAlphabet)
        (R : BinaryWord → List A.Certificate → Prop) (k : Nat),
        A.checkingLanguage R ∈ POver A.Symbol →
        ∃ (M : Machine Bool) (d : Nat), ∀ word, ∃ answer : Bool,
          (M.run (word.length ^ d + d) (M.start word)).state = .inr answer ∧
          (answer = true ↔ ∃ certificate,
            certificate.length ≤ word.length ^ k ∧ R word certificate) := by
  constructor
  · intro equality A R k checker
    have member : boundedProjection A R k ∈ PvsNP.P := by
      rw [equality]
      exact boundedProjection_mem_NP A R k checker
    exact (mem_POver_iff_exactClock (boundedProjection A R k)).mp member
  · intro solve
    apply p_eq_np_iff_np_subset_p.mpr
    rintro L ⟨A, R, checker, k, represents⟩
    have member : boundedProjection A R k ∈ PvsNP.P :=
      (mem_POver_iff_exactClock (boundedProjection A R k)).mpr (solve A R k checker)
    have same : L = boundedProjection A R k := Set.ext represents
    exact same.symm ▸ member

/-- The exact dual requires one polynomial checker whose bounded projection
defeats every deterministic machine and every polynomial clock. -/
theorem separation_iff_relation_obstruction :
    PvsNP.P ≠ PvsNP.NP ↔
      ∃ (A : CheckingAlphabet)
        (R : BinaryWord → List A.Certificate → Prop) (k : Nat),
        A.checkingLanguage R ∈ POver A.Symbol ∧
        ∀ (M : Machine Bool) (d : Nat), ∃ word,
          ¬ ∃ answer : Bool,
            (M.run (word.length ^ d + d) (M.start word)).state = .inr answer ∧
            (answer = true ↔ ∃ certificate,
              certificate.length ≤ word.length ^ k ∧ R word certificate) := by
  classical
  simpa only [not_forall, not_imp, not_exists, exists_prop] using
    not_congr equality_iff_relation_clocks

/-- A finite machine that writes its fixed answer after one physical tick. -/
def constantMachine (answer : Bool) : Machine Bool where
  State := Unit
  Symbol := Option Bool
  stateFinite := inferInstance
  symbolFinite := inferInstance
  initial := ()
  blank := none
  input := ⟨some, Option.some_injective _⟩
  input_ne_blank := by intro bit; simp
  transition := fun _ symbol => (.inr answer, symbol, .right)

theorem constantMachine_one (answer : Bool) (word : BinaryWord) :
    ((constantMachine answer).run 1 ((constantMachine answer).start word)).state =
      .inr answer := rfl

theorem constantMachine_polyTime (answer : Bool) :
    (constantMachine answer).PolyTime := by
  refine ⟨0, fun word => ⟨1, ?_, answer, constantMachine_one answer word⟩⟩
  simp

/-- Every specification admits a one-tick correct machine per individual
word. The machine choice may already contain that word's answer. -/
theorem pointwise_clocks_for_every_specification (answer : BinaryWord → Bool) :
    ∀ word, ∃ M : Machine Bool,
      M.PolyTime ∧
      (M.run (word.length ^ 0 + 0) (M.start word)).state = .inr (answer word) := by
  intro word
  exact ⟨constantMachine (answer word), constantMachine_polyTime _,
    by simpa using constantMachine_one (answer word) word⟩

/-- Swapping the fixed-machine and input quantifiers makes the SAT clock
condition true without solving the uniform problem. -/
theorem pointwise_SAT_clocks :
    ∀ word : BinaryWord, ∃ (M : Machine Bool) (d : Nat),
      Joint.Exec.BinaryBridge.AtClock M d word := by
  intro word
  obtain ⟨M, _, correct⟩ :=
    pointwise_clocks_for_every_specification
      (fun w => (Joint.Exec.BinaryBridge.solveWord w).isSome) word
  exact ⟨M, 0, correct⟩

end Resolution.MachineQuantifiers
