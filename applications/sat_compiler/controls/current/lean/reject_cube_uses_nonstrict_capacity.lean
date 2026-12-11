import HallControls
open CompatibilityPush.HallCubes CompatibilityPush.HallControls
example : checkCube smallBlock [] ∅ id Finset.univ {0} ∅ = true := by decide
