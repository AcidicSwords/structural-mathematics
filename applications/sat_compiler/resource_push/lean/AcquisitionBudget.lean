import SATFormal

/-!
# Charged acquisition and an actual-machine P versus NP interface

The ledger theorem accounts for every listed cost, including failed acquisition
and certificate checking.  The machine theorem additionally requires that every
ledger segment be an actual run of one fixed Cook machine.  Neither a small
abstract counter nor a short externally supplied proof can replace that premise.
No universal polynomial budget for the resource compiler is asserted here.
-/

namespace ResourcePush.Budget

open PvsNP
open Joint.Exec.BinaryBridge

def total (steps : Nat) (cost : Nat → Nat) : Nat :=
  (Finset.range steps).sum cost

theorem total_zero (cost : Nat → Nat) : total 0 cost = 0 := by
  simp [total]

theorem total_succ (steps : Nat) (cost : Nat → Nat) :
    total (steps + 1) cost = total steps cost + cost steps := by
  simp [total, Finset.sum_range_succ]

/-- Telescoping retains the final nonnegative potential rather than using
truncated natural subtraction. Credits are counted globally, not per stage. -/
theorem amortized_telescope (steps : Nat) (cost potential credit : Nat → Nat)
    (stepBudget : ∀ i < steps, cost i + potential (i + 1) ≤ potential i + credit i) :
    total steps cost + potential steps ≤ potential 0 + total steps credit := by
  induction steps with
  | zero => simp [total]
  | succ steps ih =>
      have before := ih (fun i hi => stepBudget i (Nat.lt_trans hi (Nat.lt_succ_self _)))
      have now := stepBudget steps (Nat.lt_succ_self _)
      rw [total_succ, total_succ]
      omega

theorem amortized_total_bound (steps : Nat) (cost potential credit : Nat → Nat)
    (stepBudget : ∀ i < steps, cost i + potential (i + 1) ≤ potential i + credit i) :
    total steps cost ≤ potential 0 + total steps credit := by
  have h := amortized_telescope steps cost potential credit stepBudget
  omega

theorem amortized_budget (steps : Nat) (cost potential credit : Nat → Nat)
    (stepBudget : ∀ i < steps, cost i + potential (i + 1) ≤ potential i + credit i)
    (initialBudget creditBudget : Nat)
    (initial : potential 0 ≤ initialBudget)
    (credits : total steps credit ≤ creditBudget) :
    total steps cost ≤ initialBudget + creditBudget :=
  (amortized_total_bound steps cost potential credit stepBudget).trans
    (Nat.add_le_add initial credits)

/-- Actual machine intervals compose in the same order as the charged ledger. -/
theorem machine_segments (M : Machine Bool) (states : Nat → M.Config)
    (cost : Nat → Nat) (steps : Nat)
    (segment : ∀ i < steps, M.run (cost i) (states i) = states (i + 1)) :
    M.run (total steps cost) (states 0) = states steps := by
  induction steps with
  | zero => simp [total]
  | succ steps ih =>
      rw [total_succ, M.run_add,
        ih (fun i hi => segment i (Nat.lt_trans hi (Nat.lt_succ_self _)))]
      exact segment steps (Nat.lt_succ_self _)

/-- A source certificate is anchored to all physical ticks of a fixed machine.
The producer of this proof object is not used as an uncharged SAT oracle. -/
structure SourceTrace (M : Machine Bool) (word : List Bool) where
  steps : Nat
  states : Nat → M.Config
  cost : Nat → Nat
  potential : Nat → Nat
  credit : Nat → Nat
  initial : states 0 = M.start word
  segment : ∀ i < steps, M.run (cost i) (states i) = states (i + 1)
  terminal : (states steps).state = .inr (solveWord word).isSome
  localBudget : ∀ i < steps,
    cost i + potential (i + 1) ≤ potential i + credit i

theorem sourceTrace_execution {M : Machine Bool} {word : List Bool}
    (trace : SourceTrace M word) :
    (M.run (total trace.steps trace.cost) (M.start word)).state =
      .inr (solveWord word).isSome := by
  rw [← trace.initial, machine_segments M trace.states trace.cost trace.steps trace.segment]
  exact trace.terminal

/-- An answer cannot be certified with zero machine work by attaching an
externally chosen answer bit: the actual initial state is running. -/
theorem sourceTrace_positive_work {M : Machine Bool} {word : List Bool}
    (trace : SourceTrace M word) : 0 < total trace.steps trace.cost := by
  have execution := sourceTrace_execution trace
  by_contra notPositive
  have zero : total trace.steps trace.cost = 0 := by omega
  rw [zero, M.run_zero] at execution
  change Sum.inl M.initial = Sum.inr (solveWord word).isSome at execution
  cases execution

theorem sourceTrace_clock {M : Machine Bool} {word : List Bool}
    (trace : SourceTrace M word) (k : Nat)
    (budget : trace.potential 0 + total trace.steps trace.credit ≤ word.length ^ k + k) :
    AtClock M k word := by
  have work := (amortized_total_bound trace.steps trace.cost trace.potential trace.credit
    trace.localBudget).trans budget
  have stopped := sourceTrace_execution trace
  unfold AtClock
  rw [M.run_eq_of_halted_le (M.start word) work stopped]
  exact stopped

/-- This is a conditional endpoint: the fixed machine, actual segment equations,
and one polynomial global credit budget all remain explicit hypotheses. -/
theorem polynomial_source_traces_imply_equality
    (M : Machine Bool) (traces : ∀ word : List Bool, SourceTrace M word)
    (initialBound creditBound : Nat → Nat)
    (initialPoly : PolynomiallyBounded initialBound)
    (creditPoly : PolynomiallyBounded creditBound)
    (initial : ∀ word, (traces word).potential 0 ≤ initialBound word.length)
    (credits : ∀ word,
      total (traces word).steps (traces word).credit ≤ creditBound word.length) :
    PvsNP.P = PvsNP.NP := by
  obtain ⟨k, bound⟩ := (polynomiallyBounded_iff_cook _).mp (initialPoly.add creditPoly)
  apply equality_iff_clock.mpr
  refine ⟨M, k, fun word => ?_⟩
  apply sourceTrace_clock (traces word) k
  exact (Nat.add_le_add (initial word) (credits word)).trans (bound word.length)

/-- A one-segment trace records a known correct run without erasing its ticks. -/
def singleTrace (M : Machine Bool) (word : List Bool) (ticks : Nat)
    (correct : (M.run ticks (M.start word)).state = .inr (solveWord word).isSome) :
    SourceTrace M word where
  steps := 1
  states := fun i => if i = 0 then M.start word else M.run ticks (M.start word)
  cost := fun _ => ticks
  potential := fun _ => 0
  credit := fun _ => ticks
  initial := by simp
  segment := by
    intro i hi
    have : i = 0 := by omega
    subst i
    simp
  terminal := by simpa using correct
  localBudget := by intro i hi; simp

/-- Exact P-versus-NP reformulation. The traces certify a single real machine;
their mere existence as short abstract proofs is not the quantified condition. -/
theorem equality_iff_polynomial_source_traces :
    PvsNP.P = PvsNP.NP ↔
      ∃ (M : Machine Bool) (traces : ∀ word : List Bool, SourceTrace M word)
        (initialBound creditBound : Nat → Nat),
        PolynomiallyBounded initialBound ∧ PolynomiallyBounded creditBound ∧
        (∀ word, (traces word).potential 0 ≤ initialBound word.length) ∧
        (∀ word, total (traces word).steps (traces word).credit ≤ creditBound word.length) := by
  constructor
  · intro eq
    obtain ⟨M, k, correct⟩ := equality_iff_clock.mp eq
    refine ⟨M, fun word => singleTrace M word (word.length ^ k + k) (correct word),
      fun _ => 0, fun n => n ^ k + k, PolynomiallyBounded.const 0,
      (polynomiallyBounded_iff_cook _).mpr ⟨k, fun _ => Nat.le_refl _⟩, ?_, ?_⟩
    · intro word
      simp [singleTrace]
    · intro word
      simp [singleTrace, total]
  · rintro ⟨M, traces, initialBound, creditBound, initialPoly, creditPoly, initial, credits⟩
    exact polynomial_source_traces_imply_equality M traces initialBound creditBound
      initialPoly creditPoly initial credits

/-- The exact dual retains quantification over every machine and every complete
actual execution family, not just one profile policy. -/
theorem separation_iff_no_polynomial_source_traces :
    PvsNP.P ≠ PvsNP.NP ↔
      ¬ ∃ (M : Machine Bool) (traces : ∀ word : List Bool, SourceTrace M word)
        (initialBound creditBound : Nat → Nat),
        PolynomiallyBounded initialBound ∧ PolynomiallyBounded creditBound ∧
        (∀ word, (traces word).potential 0 ≤ initialBound word.length) ∧
        (∀ word, total (traces word).steps (traces word).credit ≤ creditBound word.length) := by
  exact not_congr equality_iff_polynomial_source_traces

theorem constant_cost_total (steps : Nat) : total steps (fun _ => 1) = steps := by
  simp [total]

/-- Constant cost for each step and finite termination do not give a polynomial
total bound when exponentially many steps are permitted. -/
theorem finite_constant_steps_can_be_exponential :
    ¬ PolynomiallyBounded (fun n => total (2 ^ n) (fun _ => 1)) := by
  simpa only [constant_cost_total] using pow_two_not_polynomiallyBounded

end ResourcePush.Budget
