import ContinuationSignatures
open ResourcePush.ContinuationSignatures
-- Both prefixes have accepting completions, but not the same completion.
example : ∀ suffix : Fin 1 → Bool,
    accepts (fun _ => false) suffix → accepts (fun _ => true) suffix := by
  unfold accepts
  decide
