import ExtensionCompiler
open CompatibilityPush.ExtensionCompiler UniversalPush
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
example : UnifiedCompiler.isUnsupported
    (solveWithCertificates ColoringStall.source [] (fun _ => .hallCut Finset.univ)) = false := by
  have ho := unsupported_of_tag _ UnifiedCompiler.sat_fixed_source_unsupported
  rw [solveWithCertificates, ho]
  decide
