import EncodedExtension
open CompatibilityPush
example : ExtensionCompiler.isWitness
    (EncodedExtension.solveWord [] (fun _ _ => .hallCut ∅)) = true := by decide
