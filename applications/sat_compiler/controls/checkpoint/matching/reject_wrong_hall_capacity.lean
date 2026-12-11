import ClusterExamples
open CompatibilityPush.ClusterMatching CompatibilityPush.ClusterMatching.Examples
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
example : (neighbors k4Blocks (representative k4Edges) Finset.univ).card ≥ 4 := by decide
