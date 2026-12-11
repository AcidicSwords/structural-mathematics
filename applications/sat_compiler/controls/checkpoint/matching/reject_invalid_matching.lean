import ClusterControls
open CompatibilityPush.ClusterMatching CompatibilityPush.ClusterMatching.Examples
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
example : Selection k2Blocks (representative k2Edges) (fun i => if i.val = 0 then 0 else 3) := by decide
