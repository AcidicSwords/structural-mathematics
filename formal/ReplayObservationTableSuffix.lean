/-! Appended to the unchanged ReplayCompiler frontend by the table replay tool.
The actual source and certificate are those parsed in `casesOnDisk`; Python
does not translate them, or the finite table, into a second source language. -/

namespace SpectralCertificates.CompilerFrontend

open Lean CompilerCertificate

private def rawTable (j : Json) : Except String ObservationTable.RawTable := do
  keys j ["codes", "transitions", "outputs"]
  return ⟨← readList (readList Json.getNat?) (← j.getObjVal? "codes"),
    ← readList (readList Json.getNat?) (← j.getObjVal? "transitions"),
    ← readList (readList Json.getNat?) (← j.getObjVal? "outputs")⟩

open Lean Elab Term in
elab "observationTableFile%" : term => do
  let some path ← IO.getEnv "STRUCTURAL_OBSERVATION_TABLE_INPUT" |
    throwError "missing observation table path"
  let bytes ← readText path
  let result := do rawTable (← document (← bytes))
  match result with
  | .ok table => return toExpr table
  | .error err => throwError "invalid observation table input: {err}"

open Lean Elab Term in
elab "observationTableExpected%" : term => do
  let some expected ← IO.getEnv "STRUCTURAL_OBSERVATION_TABLE_EXPECTED" |
    throwError "missing observation table expectation"
  match expected with
  | "true" => return toExpr true
  | "false" => return toExpr false
  | _ => throwError "observation table expectation must be true or false"

def tableOnDisk : ObservationTable.RawTable := observationTableFile%
def tableExpected : Bool := observationTableExpected%

def Case.tableOK (row : Case) (t : ObservationTable.RawTable) : Prop :=
  match row.input, row.expect with
  | some (s, c, none), true => ObservationTable.TableOK s c t
  | _, _ => False

instance (row : Case) (t : ObservationTable.RawTable) : Decidable (row.tableOK t) := by
  unfold Case.tableOK
  split <;> infer_instance

def TableCoverage (s : Source) (c : Certificate) (t : ObservationTable.RawTable) : Prop :=
  ∀ d : Fin c.rank → Nat,
    (∀ i, d i < s.prime ^ (s.precision - exponent c i)) →
    ∃! q : Fin t.codes.length, ∀ i, ObservationTable.digits c t q.val i = d i

def Case.tableConclusion (row : Case) (t : ObservationTable.RawTable) : Prop :=
  match row.input, row.expect with
  | some (s, c, none), true =>
      ObservationTable.Conclusion s c t ∧ TableCoverage s c t
  | _, _ => False

private theorem Case.table_sound (row : Case) (t : ObservationTable.RawTable)
    (hs : row.checked = true) (ht : row.tableOK t) : row.tableConclusion t := by
  obtain ⟨input, expected⟩ := row
  cases input with
  | none => exact ht
  | some pair =>
    obtain ⟨s, c, g⟩ := pair
    cases g with
    | some query => exact ht
    | none =>
      cases expected with
      | false => exact ht
      | true =>
        change (decide (Accepted s c ∧ QueryOK s c none ∧ ExtraOK s c none) == true) = true at hs
        have hc : Accepted s c := (of_decide_eq_true (eq_of_beq hs)).1
        exact ⟨ObservationTable.table_sound s c t hc ht,
          ObservationTable.carrier_complete s c t ht⟩

def tableCasesChecked : Bool :=
  (casesOnDisk.length == 1) &&
    casesOnDisk.all (fun row => decide (row.tableOK tableOnDisk) == tableExpected)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem table_disk_checks : tableCasesChecked = true := by with_unfolding_all rfl

/-- The checked finite data give all-word source semantics and complete attained
carrier coverage.  A negative replay proves the opposite finite predicate on
the same parsed table, while retaining the positive source-certificate check. -/
theorem table_replayed (row : Case) (h : row ∈ casesOnDisk) :
    (tableExpected = true → row.tableConclusion tableOnDisk) ∧
    (tableExpected = false → ¬ row.tableOK tableOnDisk) := by
  have hs : row.checked = true := List.all_eq_true.mp disk_checks _ h
  have allTables := (Bool.and_eq_true_iff.mp table_disk_checks).2
  have ht := List.all_eq_true.mp allTables row h
  constructor
  · intro expected
    have ok : row.tableOK tableOnDisk := of_decide_eq_true (by simpa [expected] using eq_of_beq ht)
    exact row.table_sound tableOnDisk hs ok
  · intro expected
    exact of_decide_eq_false (by simpa [expected] using eq_of_beq ht)

#print axioms table_replayed

end SpectralCertificates.CompilerFrontend
