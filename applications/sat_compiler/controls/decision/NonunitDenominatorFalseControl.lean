import MatchingModularArithmetic
open ResolutionNext.MatchingModularArithmetic

-- Intentionally false: a denominator sharing factors with the modulus
-- can kill even a nonzero one-edge matching partition.
example : partitionR (fun _ _ => (12 : ZMod 12)) [0,1] ≠ 0 := by
  rw [noncoprime_clearing_alias.1]
  decide
