import SourceProfileDistinction
open ResolutionNext.ContextualZero
open ResolutionNext.SourceProfileDistinction

-- This is intentionally false. Equal positive support does not allow this
-- signed cancellation boundary to return the same answer.
example : pairing (profile fixedHidden) signedCompletion = 0 := by
  rw [actual_signed_completion_separates.1]
  decide
