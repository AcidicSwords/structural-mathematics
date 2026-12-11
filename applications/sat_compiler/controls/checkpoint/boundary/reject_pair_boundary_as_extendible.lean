import BoundaryCNFLowerBound
open CompatibilityPush.BlockResidual CompatibilityPush.BoundaryCNFLowerBound

example : 0 < (compileResidual (pairEdges 2)).eval (critical (fun _ => false)) := by
  decide
