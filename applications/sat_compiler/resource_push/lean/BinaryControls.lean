import BinaryImplication

namespace ResourcePush.BinaryControls

open PvsNP.CNF BinaryImplication

def unitFormula : Formula (Fin 1) := [[.pos 0]]
def contradictoryFormula : Formula (Fin 1) := [[.pos 0], [.neg 0]]
def tautologyFormula : Formula (Fin 1) := [[.pos 0, .neg 0]]
def emptyClauseFormula : Formula (Fin 0) := [[]]

def identityTable (a b : Fin 2) : Bool := decide (a = b)
def universalTable (_ _ : Fin 2) : Bool := true
def unitTable (a b : Fin 2) : Bool := decide (a = b ∨ (a = 1 ∧ b = 0))
def noPaths (_ _ : Fin 2) : List (Fin 2) := []
def directPaths (a b : Fin 2) : List (Fin 2) := if a = b then [] else [b]

theorem unit_table_accepted : tableCheck unitFormula unitTable directPaths = true := by decide

theorem unitCertificate : ClosureCertificate unitFormula (fun a b => unitTable a b = true) :=
  (tableCheck_sound unitFormula unitTable directPaths unit_table_accepted).1

theorem unit_canonical_model :
    Sat (canonicalAssignment unitFormula _ unitCertificate) unitFormula :=
  checked_canonical_model unitFormula unitTable directPaths (by decide)
    unit_table_accepted (by decide) (by decide)

theorem unit_rank_orientation :
    canonicalAssignment unitFormula _ unitCertificate 0 = true := by decide

theorem contradictory_table_accepted :
    tableCheck contradictoryFormula universalTable directPaths = true := by decide

theorem contradictory_source_unsat : ¬ Satisfiable contradictoryFormula := by
  intro h
  have hconsistent := ((checked_source_sat_iff contradictoryFormula universalTable directPaths
    (by decide) contradictory_table_accepted).mp h).2
  exact hconsistent 0 ⟨rfl, rfl⟩

theorem empty_clause_source_unsat : ¬ Satisfiable emptyClauseFormula := by
  rintro ⟨w, hw⟩
  exact Clause.sat_nil w (hw [] (by simp [emptyClauseFormula]))

theorem tautology_table_accepted : tableCheck tautologyFormula identityTable noPaths = true := by
  decide

theorem tautology_source_sat : Satisfiable tautologyFormula := by
  apply (checked_source_sat_iff tautologyFormula identityTable noPaths (by decide)
    tautology_table_accepted).mpr
  exact ⟨by decide, by decide⟩

def coupledFormula : Formula (Fin 2) :=
  [[.pos 0, .pos 1], [.neg 0, .pos 1], [.neg 1, .pos 0]]

def coupledTable (a b : Fin 4) : Bool := decide (2 ≤ a.val ∨ b.val < 2)

def coupledPaths (a b : Fin 4) : List (Fin 4) :=
  match a.val, b.val with
  | 0, 1 => [1]
  | 1, 0 => [0]
  | 2, 0 => [1, 0]
  | 2, 1 => [1]
  | 2, 3 => [3]
  | 3, 0 => [0]
  | 3, 1 => [0, 1]
  | 3, 2 => [2]
  | _, _ => []

theorem coupled_table_accepted : tableCheck coupledFormula coupledTable coupledPaths = true := by
  decide

theorem coupledCertificate : ClosureCertificate coupledFormula (fun a b => coupledTable a b = true) :=
  (tableCheck_sound coupledFormula coupledTable coupledPaths coupled_table_accepted).1

theorem coupled_canonical_model :
    Sat (canonicalAssignment coupledFormula _ coupledCertificate) coupledFormula :=
  checked_canonical_model coupledFormula coupledTable coupledPaths (by decide)
    coupled_table_accepted (by decide) (by decide)

theorem coupled_assignment_explicit :
    canonicalAssignment coupledFormula _ coupledCertificate 0 = true ∧
      canonicalAssignment coupledFormula _ coupledCertificate 1 = true := by decide

/-- Omitting source unit edges is rejected by actual source-edge inclusion. -/
theorem omitted_unit_rejected : tableCheck unitFormula identityTable noPaths = false := by decide

/-- Inventing the reverse unit path is rejected even though the proposed table
is reflexive/transitive and contains every real source edge. -/
theorem invented_path_rejected : tableCheck unitFormula universalTable directPaths = false := by
  decide

/-- A flipped rank comparison would assign the forced positive unit false. -/
def wrongDirection : Fin 1 → Bool := fun v =>
  decide (rank (fun a b => unitTable a b = true) unitCertificate.reflexive
    (literalCode (.pos v)) <
    rank (fun a b => unitTable a b = true) unitCertificate.reflexive
      (literalCode (.neg v)))

theorem wrong_direction_fails_unit : ¬ Sat wrongDirection unitFormula := by
  intro h
  have hunit := (Clause.sat_singleton wrongDirection (.pos 0)).mp
    (h [.pos 0] (by simp [unitFormula]))
  have hfalse : wrongDirection 0 = false := by decide
  simp [Literal.Sat, hfalse] at hunit

end ResourcePush.BinaryControls
