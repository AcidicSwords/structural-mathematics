import BoundaryComposition
open PvsNP.CNF CompatibilityPush.BlockResidual CompatibilityPush.BoundaryComposition

example : 0 < goalLiftCount ([] : Formula Unit) ([] : List (Fin 1 × Unit))
    [[Literal.neg (Sum.inl 0)]] (fun _ => false) := by
  decide
