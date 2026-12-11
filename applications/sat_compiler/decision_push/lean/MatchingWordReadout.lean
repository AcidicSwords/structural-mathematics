import MatchingModularArithmetic
import ModularReadout

/-! Actual graph arithmetic at the explicit linear-bit word modulus. This
bridge requires the graph-to-wordNetwork correspondence; it does not assume
that a yet-unconstructed universal graph allocator has that property. -/
namespace ResolutionNext.MatchingWordReadout

open ResolutionNext.MatchingModularArithmetic
open ResolutionNext.ModularReadout

/-- Exact modular graph readout for any graph already proved to represent
the source word. The modulus need not be prime, and all denominators are explicit. -/
theorem graph_residue_nonzero_iff_CNFSAT (source : PvsNP.BinaryWord)
    (w : Nat → Nat → ℚ) (V : List Nat)
    (hweights : ∀ a b, Integral12 (w a b))
    (hrepresentation : SignedMatchingEscape.partition w V = SignedSourceAdapter.wordNetwork source) :
    partitionR (fun a b => (scaledInteger (w a b) : ZMod (readModulus source.length))) V ≠ 0 ↔
      source ∈ PvsNP.CNFSAT := by
  have hcount : SignedMatchingEscape.partition w V = (wordCount source : ℚ) :=
    hrepresentation.trans (wordNetwork_eq_count source)
  have hbound : wordCount source < readModulus source.length :=
    lt_of_le_of_lt (wordCount_bound source) (readModulus_large source.length)
  have hzero := dictionary_modular_zero_iff (readModulus source.length)
    (readModulus_coprime source.length) w hweights V (wordCount source) hcount hbound
  have hn : wordCount source ≠ 0 ↔ source ∈ PvsNP.CNFSAT := by
    simpa only [count_mod_readModulus] using word_residue_nonzero_iff_CNFSAT source
  exact (not_congr hzero).trans hn

end ResolutionNext.MatchingWordReadout
