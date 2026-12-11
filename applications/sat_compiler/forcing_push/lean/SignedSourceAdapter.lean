import SATFormal
import SignedCNFTensorNetwork

/-!
# Actual encoded CNF sources have linear-size signed tensor descriptions

This adapter uses the existing, proved source-index bound from SATFormal.
The bit length is the actual `PvsNP.CNFCode.encode F` length.  No promise that
an externally supplied variable-universe size is small is assumed.

For finite variable domains the literal adapter preserves every assignment
and therefore model count.  For a Nat-variable source the index bounding
preserves satisfiability; the reported exact count is over Fin (N+1), not
over all Nat-indexed assignments.

The size results count local tensor cells and local gadget vertices.  They
do not claim polynomial evaluation of the contraction, a Turing-machine
runtime theorem, or a concrete globally relabeled graph instance.
-/

namespace SignedSourceAdapter

open SignedTensorAssembly
open SignedCNFTensorNetwork

def translateLiteral {n : Nat} : PvsNP.CNF.Literal (Fin n) → Literal n
  | .pos i => ⟨i, false⟩
  | .neg i => ⟨i, true⟩

def translateClause {n : Nat} (c : PvsNP.CNF.Clause (Fin n)) : Clause n :=
  c.map translateLiteral

def translateFormula {n : Nat} (f : PvsNP.CNF.Formula (Fin n)) : CNF n :=
  f.map translateClause

theorem literal_correct {n : Nat} (a : Assignment n) (l : PvsNP.CNF.Literal (Fin n)) :
    evalLiteral a (translateLiteral l) = true ↔ l.Sat a := by
  cases l <;>
    simp [evalLiteral, translateLiteral, literalValue, PvsNP.CNF.Literal.Sat]

theorem clause_correct {n : Nat} (a : Assignment n) (c : PvsNP.CNF.Clause (Fin n)) :
    evalClause a (translateClause c) = true ↔ c.Sat a := by
  simp [evalClause, translateClause, PvsNP.CNF.Clause.Sat, literal_correct]

theorem formula_correct {n : Nat} (a : Assignment n) (f : PvsNP.CNF.Formula (Fin n)) :
    evalCNF a (translateFormula f) = true ↔ PvsNP.CNF.Sat a f := by
  simp [evalCNF, translateFormula, PvsNP.CNF.Sat, clause_correct]

theorem satisfiable_preserved {n : Nat} (f : PvsNP.CNF.Formula (Fin n)) :
    (∃ a : Assignment n, evalCNF a (translateFormula f) = true) ↔
      PvsNP.CNF.Satisfiable f :=
  exists_congr fun a => formula_correct a f

noncomputable def finiteModelCount {n : Nat} (f : PvsNP.CNF.Formula (Fin n)) : Nat := by
  classical
  exact (Finset.univ.filter fun a : Fin n → Bool => PvsNP.CNF.Sat a f).card

theorem modelCount_preserved {n : Nat} (f : PvsNP.CNF.Formula (Fin n)) :
    modelCount (translateFormula f) = finiteModelCount f := by
  classical
  unfold modelCount finiteModelCount
  congr 1
  apply Finset.filter_congr
  intro a ha
  exact formula_correct a f

theorem finite_network_nonzero_iff {n : Nat} (f : PvsNP.CNF.Formula (Fin n)) :
    fullCNFNetwork (translateFormula f) ≠ 0 ↔ PvsNP.CNF.Satisfiable f := by
  rw [fullCNFNetwork_nonzero_iff, satisfiable_preserved]

theorem translate_size {n : Nat} (f : PvsNP.CNF.Formula (Fin n)) :
    literalOccurrences (translateFormula f) + (translateFormula f).length =
      PvsNP.CNF.size f := by
  induction f with
  | nil => simp [translateFormula, literalOccurrences]
  | cons c rest ih =>
      simp only [translateFormula, literalOccurrences, List.map_cons, List.sum_cons,
        List.length_cons, translateClause, List.length_map, PvsNP.CNF.size_cons] at *
      omega

def translatedSource (f : PvsNP.CNF.Formula Nat) :
    CNF ((PvsNP.CNFCode.encode f).length + 1) :=
  translateFormula (GlobalPush.QuadraticCircuit.boundedFormula f)

noncomputable def sourceNetwork (f : PvsNP.CNF.Formula Nat) : ℚ :=
  fullCNFNetwork (translatedSource f)

/-- Exact existence preservation for the actual upstream CNF source. -/
theorem source_nonzero_iff_satisfiable (f : PvsNP.CNF.Formula Nat) :
    sourceNetwork f ≠ 0 ↔ PvsNP.CNF.Satisfiable f := by
  rw [sourceNetwork, translatedSource, finite_network_nonzero_iff,
    GlobalPush.QuadraticCircuit.boundedFormula_satisfiable_iff]

/-- This connects to the existing binary-word CNFSAT language, rather than
to a replacement satisfiability predicate. -/
theorem source_nonzero_iff_encoded_CNFSAT (f : PvsNP.CNF.Formula Nat) :
    sourceNetwork f ≠ 0 ↔ PvsNP.CNFCode.encode f ∈ PvsNP.CNFSAT := by
  rw [source_nonzero_iff_satisfiable, PvsNP.encode_mem_CNFSAT_iff]

/-- The exact count is that of the explicitly bounded finite formula. -/
theorem source_count_exact (f : PvsNP.CNF.Formula Nat) :
    sourceNetwork f =
      (finiteModelCount (GlobalPush.QuadraticCircuit.boundedFormula f) : ℚ) := by
  rw [sourceNetwork, translatedSource, fullCNFNetwork_eq_modelCount, modelCount_preserved]

/-- Literal occurrences plus clauses fit in the actual encoded source length.
The existing `boundedFormula` changes names but preserves this size. -/
theorem source_size_bound (f : PvsNP.CNF.Formula Nat) :
    literalOccurrences (translatedSource f) + (translatedSource f).length ≤
      (PvsNP.CNFCode.encode f).length := by
  unfold translatedSource
  rw [translate_size, GlobalPush.QuadraticCircuit.boundedFormula,
    PvsNP.CNF.size_mapAtoms]
  exact GlobalPush.QuadraticCircuit.formula_size_le_encoded f

theorem source_cell_bound (f : PvsNP.CNF.Formula Nat) :
    fullCells (translatedSource f) ≤ 31 * (PvsNP.CNFCode.encode f).length + 1 := by
  have hcells := full_cell_bound (translatedSource f)
  have hsize := source_size_bound f
  omega

theorem source_local_vertex_bound (f : PvsNP.CNF.Formula Nat) :
    fullLocalVertices (translatedSource f) ≤
      122 * (PvsNP.CNFCode.encode f).length + 2 := by
  have hvertices := full_local_vertex_bound (translatedSource f)
  have hsize := source_size_bound f
  omega

/-- Total language-level semantics.  Malformed words receive the zero scalar
instead of an arbitrary interpretation as a formula. -/
noncomputable def wordNetwork (w : PvsNP.BinaryWord) : ℚ :=
  match PvsNP.CNFCode.decode w with
  | none => 0
  | some f => sourceNetwork f

theorem word_nonzero_iff_CNFSAT (w : PvsNP.BinaryWord) :
    wordNetwork w ≠ 0 ↔ w ∈ PvsNP.CNFSAT := by
  cases h : PvsNP.CNFCode.decode w with
  | none => simp [wordNetwork, h, PvsNP.CNFSAT]
  | some f => simp [wordNetwork, h, PvsNP.CNFSAT, source_nonzero_iff_satisfiable]

def wordCells (w : PvsNP.BinaryWord) : Nat :=
  match PvsNP.CNFCode.decode w with
  | none => 1
  | some f => fullCells (translatedSource f)

def wordLocalVertices (w : PvsNP.BinaryWord) : Nat :=
  match PvsNP.CNFCode.decode w with
  | none => 1
  | some f => fullLocalVertices (translatedSource f)

theorem word_cell_bound (w : PvsNP.BinaryWord) :
    wordCells w ≤ 31 * w.length + 1 := by
  cases h : PvsNP.CNFCode.decode w with
  | none => simp [wordCells, h]
  | some f =>
      simp only [wordCells, h]
      rw [PvsNP.CNFCode.decode_eq_some_iff.mp h]
      exact source_cell_bound f

theorem word_local_vertex_bound (w : PvsNP.BinaryWord) :
    wordLocalVertices w ≤ 122 * w.length + 2 := by
  cases h : PvsNP.CNFCode.decode w with
  | none => simp [wordLocalVertices, h]
  | some f =>
      simp only [wordLocalVertices, h]
      rw [PvsNP.CNFCode.decode_eq_some_iff.mp h]
      exact source_local_vertex_bound f

end SignedSourceAdapter

#print axioms SignedSourceAdapter.formula_correct
#print axioms SignedSourceAdapter.modelCount_preserved
#print axioms SignedSourceAdapter.source_nonzero_iff_encoded_CNFSAT
#print axioms SignedSourceAdapter.source_count_exact
#print axioms SignedSourceAdapter.source_size_bound
#print axioms SignedSourceAdapter.source_cell_bound
#print axioms SignedSourceAdapter.source_local_vertex_bound
#print axioms SignedSourceAdapter.word_nonzero_iff_CNFSAT
#print axioms SignedSourceAdapter.word_cell_bound
#print axioms SignedSourceAdapter.word_local_vertex_bound
