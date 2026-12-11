import ClusterRawExamples
open CompatibilityPush.ClusterMatching UniversalPush
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
example : readRawCertificate ColoringStall.source
    (fun parsed => .matching (Vector.ofFn (fun _ => 0))) ≠ .unsupported := by decide
