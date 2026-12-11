import BoundaryComposition
open CompatibilityPush.BlockResidual

example : 0 < residualCount ([] : List (Fin 2 × Unit)) (fun _ => false) % 3 := by
  decide
