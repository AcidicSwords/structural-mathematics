import HallControls
open CompatibilityPush.HallCubes CompatibilityPush.HallControls
example : checkCube smallBlock [] {1} id Finset.univ ∅ {1} = true := by decide
