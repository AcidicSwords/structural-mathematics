import PinProfileControls
open CompatibilityPush.ConditionedMatching CompatibilityPush.PinProfileControls
example : SafePins oneEdge {0, 2} := by
  simp only [SafePins, oneEdge, List.mem_singleton, forall_eq]
  decide
