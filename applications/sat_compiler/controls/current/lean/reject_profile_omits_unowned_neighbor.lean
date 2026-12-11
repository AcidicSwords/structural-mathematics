import PinProfileControls
open CompatibilityPush.PinProfile CompatibilityPush.PinProfileControls
example : outsideNeighbors oneEdge {0, 1} {1} = outsideNeighbors oneEdge {0, 1} {0} := by decide
