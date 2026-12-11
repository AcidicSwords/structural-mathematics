import BoundaryComposition
open PvsNP.CNF PreservationPush.SourceHornClosure CompatibilityPush.BlockResidual

example : ∃ inside : Fin 1 → Bool,
    formulaValue (join inside (fun _ : Unit => true))
      (source ([] : Formula Unit) [(0, ())]) = true := by
  decide
