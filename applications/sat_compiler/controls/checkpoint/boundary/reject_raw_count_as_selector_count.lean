import BoundaryComposition
open CompatibilityPush.BlockResidual

example : residualCount ([] : List (Fin 2 × Unit)) (fun _ => false) = 2 := by
  decide
