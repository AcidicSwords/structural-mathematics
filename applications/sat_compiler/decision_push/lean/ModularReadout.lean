import SATFormal
import ExactCountSpectrum
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.GCD.Basic

/-!
# An exact finite-bit modular readout specification

The global signed contraction is already a natural-number model count.  Its
bit length is linear in the actual source word length.  Consequently an
explicit modulus, coprime to every local denominator, preserves zero exactly.
This is a semantic reduction, not a fast evaluator of the residue.

Fixed residue profiles fail even on compact, genuinely translated CNFs.
The failure does not apply to source-dependent moduli with enough range.
-/

namespace ResolutionNext.ModularReadout

open SignedTensorAssembly SignedCNFTensorNetwork SignedSourceAdapter
open ResolutionNext.ExactCountSpectrum
open scoped BigOperators

set_option linter.unusedSimpArgs false

theorem modelCount_bound {n : Nat} (f : CNF n) : modelCount f ≤ 2 ^ n := by
  calc
    _ ≤ (Finset.univ : Finset (Assignment n)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = _ := by simp [Assignment]

theorem finiteModelCount_bound {n : Nat} (f : PvsNP.CNF.Formula (Fin n)) :
    finiteModelCount f ≤ 2 ^ n := by
  rw [← modelCount_preserved]
  exact modelCount_bound _

noncomputable def wordCount (w : PvsNP.BinaryWord) : Nat :=
  match PvsNP.CNFCode.decode w with
  | none => 0
  | some f => finiteModelCount (GlobalPush.QuadraticCircuit.boundedFormula f)

theorem wordNetwork_eq_count (w : PvsNP.BinaryWord) :
    wordNetwork w = (wordCount w : ℚ) := by
  cases h : PvsNP.CNFCode.decode w with
  | none => simp [wordNetwork, wordCount, h]
  | some f => simp [wordNetwork, wordCount, h, source_count_exact]

theorem wordCount_bound (w : PvsNP.BinaryWord) : wordCount w ≤ 2 ^ (w.length + 1) := by
  cases h : PvsNP.CNFCode.decode w with
  | none => simp [wordCount, h]
  | some f =>
      simp only [wordCount, h]
      rw [PvsNP.CNFCode.decode_eq_some_iff.mp h]
      exact finiteModelCount_bound _

/-- The modulus is given explicitly; no prime search is assumed. -/
def readModulus (N : Nat) : Nat := 12 * 2 ^ (N + 1) + 1

theorem readModulus_large (N : Nat) : 2 ^ (N + 1) < readModulus N := by
  unfold readModulus
  omega

theorem readModulus_coprime (N : Nat) : Nat.Coprime 12 (readModulus N) := by
  unfold readModulus
  rw [Nat.add_comm, Nat.coprime_add_mul_left_right]
  simp

/-- The numeric modulus is exponential, but its binary description is linear. -/
theorem readModulus_bits (N : Nat) : (readModulus N).size ≤ N + 5 := by
  apply Nat.size_le.mpr
  have hp : 0 < 2 ^ (N + 1) := pow_pos (by decide) _
  have he : N + 5 = (N + 1) + 4 := by omega
  rw [he, pow_add]
  norm_num
  unfold readModulus
  nlinarith

theorem count_mod_readModulus (w : PvsNP.BinaryWord) :
    wordCount w % readModulus w.length = wordCount w :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (wordCount_bound w) (readModulus_large w.length))

/-- An exact residue at this source-dependent modulus suffices for SAT.
No algorithm for computing that residue is asserted by this theorem. -/
theorem word_residue_nonzero_iff_CNFSAT (w : PvsNP.BinaryWord) :
    wordCount w % readModulus w.length ≠ 0 ↔ w ∈ PvsNP.CNFSAT := by
  rw [count_mod_readModulus]
  have h := word_nonzero_iff_CNFSAT w
  rw [wordNetwork_eq_count] at h
  exact_mod_cast h

theorem word_residue_zero_iff_unsat (w : PvsNP.BinaryWord) :
    wordCount w % readModulus w.length = 0 ↔ w ∉ PvsNP.CNFSAT := by
  simpa only [not_not] using not_congr (word_residue_nonzero_iff_CNFSAT w)

/-- Every fixed finite family of positive moduli is simultaneously fooled
by one satisfiable compact CNF: choose its exact count to be their product. -/
theorem fixed_moduli_counterexample (S : Finset Nat) (hS : ∀ q ∈ S, 0 < q)
    (n : Nat) (hn : (∏ q ∈ S, q) ≤ 2 ^ n) :
    ∃ f : CNF n,
      f.length ≤ n + 1 ∧ literalOccurrences f ≤ n * (n + 1) ∧
      fullCNFNetwork f ≠ 0 ∧ ∀ q ∈ S, modelCount f % q = 0 := by
  let Q := ∏ q ∈ S, q
  have hQ : 0 < Q := Finset.prod_pos hS
  refine ⟨threshold n Q, threshold_clause_bound n Q,
    threshold_literal_bound n Q, ?_, ?_⟩
  · rw [threshold_network n Q hn]
    exact_mod_cast (Nat.ne_of_gt hQ)
  · intro q hq
    rw [threshold_count n Q hn]
    exact Nat.mod_eq_zero_of_dvd (Finset.dvd_prod_of_mem id hq)

end ResolutionNext.ModularReadout

#print axioms ResolutionNext.ModularReadout.word_residue_nonzero_iff_CNFSAT
#print axioms ResolutionNext.ModularReadout.readModulus_bits
#print axioms ResolutionNext.ModularReadout.fixed_moduli_counterexample
