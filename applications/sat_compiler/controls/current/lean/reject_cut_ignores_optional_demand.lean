import HallControls
open CompatibilityPush.SymbolicMatching CompatibilityPush.SymbolicHall CompatibilityPush.HallControls
example : cutValue (compile smallBlock [] {0} id) {0} Finset.univ ∅ = false := by decide
