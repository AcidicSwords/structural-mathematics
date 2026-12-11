import SATFormal

/-!
# Succinct row lookup carries source unsatisfiability into global validity

An actual circuit with one extra gate generates a Boolean row table whose
first half is zero and whose second half is the source circuit's truth table.
Checking every adjacent row against the identity transition is equivalent to
the source circuit having no accepting input.

The same assertion is realized by actual Cook-machine configurations after a
one-tick rejector has halted: every later row must retain the same halted
configuration. Thus the issue is checking an arbitrary supplied succinct
history, even for a fixed trivial machine, not the runtime of that machine.

The source-CNF construction has polynomially bounded circuit descriptions.
No physical runtime theorem for constructing/deciding those descriptions is
claimed, and no unrestricted complexity-class separation follows.
-/

namespace ForcingPush.SuccinctTraceValidity

open PvsNP PvsNP.Circuits

/-- Every supplied row must be the next identity-transition state. -/
def IdleRows : Bool → List Bool → Prop
  | _, [] => True
  | previous, value :: rest => previous = value ∧ IdleRows value rest

theorem idleRows_iff (initial : Bool) (rows : List Bool) :
    IdleRows initial rows ↔ ∀ value ∈ rows, value = initial := by
  induction rows generalizing initial with
  | nil => simp [IdleRows]
  | cons value rest ih =>
    simp only [IdleRows, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩

/-- Verify the actual transition between every consecutive supplied configuration. -/
def PhysicalRows (M : Machine Bool) : M.Config → List M.Config → Prop
  | _, [] => True
  | previous, value :: rest => M.tick previous = value ∧ PhysicalRows M value rest

def halted (M : Machine Bool) (tape : M.Tape) (value : Bool) : M.Config :=
  ⟨.inr value, tape⟩

theorem halted_injective (M : Machine Bool) (tape : M.Tape) :
    Function.Injective (halted M tape) := by
  intro a b h
  exact Sum.inr.inj (congrArg Machine.Config.state h)

theorem physical_halted_iff_idle (M : Machine Bool) (tape : M.Tape)
    (initial : Bool) (rows : List Bool) :
    PhysicalRows M (halted M tape initial) (rows.map (halted M tape)) ↔
      IdleRows initial rows := by
  induction rows generalizing initial with
  | nil => rfl
  | cons value rest ih =>
    simp only [List.map_cons, PhysicalRows, IdleRows, halted, Machine.tick_halted]
    rw [← ih]
    constructor
    · rintro ⟨h, hr⟩
      exact ⟨Sum.inr.inj (congrArg Machine.Config.state h), hr⟩
    · rintro ⟨rfl, hr⟩
      exact ⟨rfl, hr⟩

/-- First input bit selects the source truth table; a false first bit forces zero. -/
def rowCircuit {n : Nat} (c : BooleanCircuit n) : BooleanCircuit (n + 1) :=
  .binary .and (.input 0) (c.mapInputs Fin.succ)

@[simp] theorem rowCircuit_eval {n : Nat} (c : BooleanCircuit n)
    (x : Fin (n + 1) → Bool) :
    (rowCircuit c).eval x = (x 0 && c.eval (x ∘ Fin.succ)) := by
  simp [rowCircuit, BinaryOp.eval]

@[simp] theorem rowCircuit_size {n : Nat} (c : BooleanCircuit n) :
    (rowCircuit c).size = c.size + 1 := by
  simp [rowCircuit]

def rows {n : Nat} (c : BooleanCircuit n) : List Bool :=
  truthTable (n + 1) (rowCircuit c).eval

theorem rows_length {n : Nat} (c : BooleanCircuit n) :
    (rows c).length = 2 ^ (n + 1) := length_truthTable _ _

/-- The representation really has an initial zero block, followed by the truth table. -/
theorem rows_split {n : Nat} (c : BooleanCircuit n) :
    rows c = List.replicate (2 ^ n) false ++ truthTable n c.eval := by
  simp only [rows, truthTable, AssignmentQueryTree.allAssignments,
    List.map_append, List.map_map, Function.comp_def, rowCircuit_eval,
    Fin.cases_zero, Fin.cases_succ, Bool.false_and, Bool.true_and]
  simp [AssignmentQueryTree.length_allAssignments]

theorem rows_initial_false {n : Nat} (c : BooleanCircuit n) :
    (rows c).head? = some false := by
  rw [rows_split, List.head?_append, List.head?_replicate]
  simp

theorem idle_truthTable_iff (n : Nat) (f : (Fin n → Bool) → Bool) :
    IdleRows false (truthTable n f) ↔ ∀ x, f x = false := by
  rw [idleRows_iff]
  constructor
  · intro h x
    exact h _ (List.mem_map.mpr ⟨x, AssignmentQueryTree.mem_allAssignments x, rfl⟩)
  · intro h value hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    exact h x

theorem idle_rows_iff_no_accept {n : Nat} (c : BooleanCircuit n) :
    IdleRows false (rows c) ↔ ¬ ∃ x, c.eval x = true := by
  rw [rows, idle_truthTable_iff]
  constructor
  · intro h ⟨x, hx⟩
    have hz := h (Fin.cases true x)
    simp [hx, Function.comp_def] at hz
  · intro h x
    have hz : c.eval (x ∘ Fin.succ) = false := by
      cases hc : c.eval (x ∘ Fin.succ) with
      | false => rfl
      | true => exact (h ⟨_, hc⟩).elim
    simp [hz]

theorem first_true_split (xs : List Bool) (h : true ∈ xs) :
    ∃ k rest, xs = List.replicate k false ++ true :: rest := by
  induction xs with
  | nil => simp at h
  | cons value xs ih =>
    cases value with
    | false =>
      have hx : true ∈ xs := by simpa using h
      obtain ⟨k, rest, hk⟩ := ih hx
      exact ⟨k + 1, rest, by simp [List.replicate_succ, hk]⟩
    | true => exact ⟨0, xs, rfl⟩

/-- A satisfying input gives a concrete first false-to-true boundary in the supplied rows. -/
theorem rows_first_violation_of_accept {n : Nat} (c : BooleanCircuit n)
    (x : Fin n → Bool) (hx : c.eval x = true) :
    ∃ k rest, rows c = List.replicate (k + 1) false ++ true :: rest := by
  have hm : true ∈ rows c := by
    apply List.mem_map.mpr
    exact ⟨Fin.cases true x, AssignmentQueryTree.mem_allAssignments _,
      by simp [Function.comp_def, hx]⟩
  obtain ⟨k, rest, hk⟩ := first_true_split (rows c) hm
  cases k with
  | zero =>
    have hi := rows_initial_false c
    simp [hk] at hi
  | succ k => exact ⟨k, rest, hk⟩

/-- The machine rejects every input after one physical transition. -/
def rejector : Machine Bool := Resolution.MachineQuantifiers.constantMachine false

def afterFirstTick : rejector.Config := rejector.tick (rejector.start [])

theorem afterFirstTick_eq_halted :
    afterFirstTick = halted rejector afterFirstTick.tape false := rfl

def claimedRun {n : Nat} (c : BooleanCircuit n) : List rejector.Config :=
  afterFirstTick :: (rows c).map (halted rejector afterFirstTick.tape)

/-- An actual fixed machine and actual transition relation realize the verification reduction. -/
theorem physical_claimedRun_iff_no_accept {n : Nat} (c : BooleanCircuit n) :
    PhysicalRows rejector (rejector.start []) (claimedRun c) ↔
      ¬ ∃ x, c.eval x = true := by
  simp only [claimedRun, PhysicalRows, afterFirstTick, true_and]
  change PhysicalRows rejector (halted rejector afterFirstTick.tape false)
    ((rows c).map (halted rejector afterFirstTick.tape)) ↔ _
  rw [physical_halted_iff_idle, idle_rows_iff_no_accept]

/-- The fixed machine itself has a trivially valid succinct history at every arity. -/
theorem constant_false_claimedRun_valid (n : Nat) :
    PhysicalRows rejector (rejector.start [])
      (claimedRun (BooleanCircuit.const n false)) := by
  rw [physical_claimedRun_iff_no_accept]
  simp

/-- Initial validity does not validate an arbitrary different supplied generator. -/
theorem constant_true_claimedRun_invalid (n : Nat) :
    ¬ PhysicalRows rejector (rejector.start [])
      (claimedRun (BooleanCircuit.const n true)) := by
  rw [physical_claimedRun_iff_no_accept]
  simp

/-- The witnessed Boolean boundary is a violated transition of the actual Cook machine. -/
theorem physical_first_violation_of_accept {n : Nat} (c : BooleanCircuit n)
    (x : Fin n → Bool) (hx : c.eval x = true) :
    ∃ before after,
      claimedRun c = before ++ halted rejector afterFirstTick.tape false ::
        halted rejector afterFirstTick.tape true :: after ∧
      rejector.tick (halted rejector afterFirstTick.tape false) ≠
        halted rejector afterFirstTick.tape true := by
  obtain ⟨k, rest, hk⟩ := rows_first_violation_of_accept c x hx
  refine ⟨afterFirstTick :: List.replicate k (halted rejector afterFirstTick.tape false),
    rest.map (halted rejector afterFirstTick.tape), ?_, ?_⟩
  · simp [claimedRun, hk, List.map_append, List.map_replicate, List.replicate_succ',
      List.append_assoc]
  · intro heq
    have h := congrArg Machine.Config.state heq
    simp [halted, Machine.tick_halted] at h

open GlobalPush.QuadraticCircuit

/-- The source compiler gives a finite circuit directly from the actual binary CNF. -/
def sourceCircuit (F : CNF.Formula Nat) :
    BooleanCircuit ((CNFCode.encode F).length + 2) :=
  rowCircuit (encodedFormulaCircuit F)

theorem source_claimedRun_iff_unsat (F : CNF.Formula Nat) :
    PhysicalRows rejector (rejector.start []) (claimedRun (encodedFormulaCircuit F)) ↔
      ¬ CNF.Satisfiable F := by
  rw [physical_claimedRun_iff_no_accept]
  apply not_congr
  change (∃ x, (formulaCircuit (boundedFormula F)).eval x = true) ↔ _
  simp only [formulaCircuit_correct]
  exact boundedFormula_satisfiable_iff F

theorem source_physical_violation_of_sat (F : CNF.Formula Nat) (hF : CNF.Satisfiable F) :
    ∃ before after,
      claimedRun (encodedFormulaCircuit F) = before ++
        halted rejector afterFirstTick.tape false ::
        halted rejector afterFirstTick.tape true :: after ∧
      rejector.tick (halted rejector afterFirstTick.tape false) ≠
        halted rejector afterFirstTick.tape true := by
  obtain ⟨x, hx⟩ := (boundedFormula_satisfiable_iff F).mpr hF
  apply physical_first_violation_of_accept (encodedFormulaCircuit F) x
  exact (formulaCircuit_correct (boundedFormula F) x).mpr hx

theorem sourceCircuit_size (F : CNF.Formula Nat) :
    (sourceCircuit F).size ≤ 2 * (CNFCode.encode F).length + 2 := by
  have h := encodedFormulaCircuit_size F
  simp only [sourceCircuit, rowCircuit_size]
  omega

def sourceCode (F : CNF.Formula Nat) : List Bool :=
  encodeCircuit (2 * (CNFCode.encode F).length + 2) (sourceCircuit F)

theorem decode_sourceCode (F : CNF.Formula Nat) :
    decodeCircuit ((CNFCode.encode F).length + 2)
      (2 * (CNFCode.encode F).length + 2) (sourceCode F) = some (sourceCircuit F) :=
  decodeCircuit_encodeCircuit _ _ (sourceCircuit_size F)

/-- Concrete description length, with source-derived arity and gate budget. -/
theorem sourceCode_length_le (F : CNF.Formula Nat) :
    (sourceCode F).length ≤ 12 * (CNFCode.encode F).length ^ 2 +
      44 * (CNFCode.encode F).length + 36 := by
  let L := (CNFCode.encode F).length
  have hw : circuitFieldWidth (L + 2) (2 * L + 2) ≤ 3 * L + 5 := by
    have h := Nat.log2_le_self ((L + 2) + (2 * L + 2))
    simp only [circuitFieldWidth]
    omega
  have hs := length_encodeCircuit_le (2 * L + 2) (sourceCircuit F) (sourceCircuit_size F)
  have hmul := Nat.mul_le_mul_left (2 * L + 2)
    (show 3 + 2 * circuitFieldWidth (L + 2) (2 * L + 2) ≤ 3 + 2 * (3 * L + 5) by omega)
  change (encodeCircuit (2 * L + 2) (sourceCircuit F)).length ≤ _
  calc
    _ ≤ 2 * circuitFieldWidth (L + 2) (2 * L + 2) +
        (2 * L + 2) * (3 + 2 * circuitFieldWidth (L + 2) (2 * L + 2)) := hs
    _ ≤ 2 * (3 * L + 5) + (2 * L + 2) * (3 + 2 * (3 * L + 5)) := by omega
    _ = 12 * L ^ 2 + 44 * L + 36 := by ring

/-- Adding unary arity/budget headers still gives a polynomial finite word. -/
def framedSourceCode (F : CNF.Formula Nat) : List Bool :=
  CNFCode.encodeIndex ((CNFCode.encode F).length + 2) ++
    CNFCode.encodeIndex (2 * (CNFCode.encode F).length + 2) ++ sourceCode F

open private CNFCode.parseIndex CNFCode.parseIndex_encode_append from PvsNP.SAT.BinaryEncoding

/-- Parse both self-delimiting headers and then the complete circuit body. -/
def decodeFramedSourceCode (bits : List Bool) : Option (Σ n : Nat, Nat × BooleanCircuit n) := do
  let (n, rest) ← CNFCode.parseIndex bits
  let (s, body) ← CNFCode.parseIndex rest
  let c ← decodeCircuit n s body
  return ⟨n, s, c⟩

theorem decode_framedSourceCode (F : CNF.Formula Nat) :
    decodeFramedSourceCode (framedSourceCode F) =
      some ⟨(CNFCode.encode F).length + 2,
        2 * (CNFCode.encode F).length + 2, sourceCircuit F⟩ := by
  simp [decodeFramedSourceCode, framedSourceCode, List.append_assoc,
    CNFCode.parseIndex_encode_append, decode_sourceCode]

/-- The complete-word property includes parsing and every actual physical transition. -/
def FramedHistoryValid (bits : List Bool) : Prop :=
  match decodeFramedSourceCode bits with
  | none => False
  | some ⟨n, _, c⟩ => PhysicalRows rejector (rejector.start [])
      (afterFirstTick :: (truthTable n c.eval).map (halted rejector afterFirstTick.tape))

theorem framedSourceCode_valid_iff_unsat (F : CNF.Formula Nat) :
    FramedHistoryValid (framedSourceCode F) ↔ ¬ CNF.Satisfiable F := by
  unfold FramedHistoryValid
  rw [decode_framedSourceCode]
  exact source_claimedRun_iff_unsat F

theorem framedSourceCode_length_le (F : CNF.Formula Nat) :
    (framedSourceCode F).length ≤ 12 * (CNFCode.encode F).length ^ 2 +
      47 * (CNFCode.encode F).length + 42 := by
  have h := sourceCode_length_le F
  have lengthIndex (n : Nat) : (CNFCode.encodeIndex n).length = n + 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [CNFCode.encodeIndex, ih]
  simp only [framedSourceCode, List.length_append, lengthIndex]
  omega

end ForcingPush.SuccinctTraceValidity
