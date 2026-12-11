import AlphabetProjection
open NextResolution.AlphabetProjection
-- Dropping the distinct-letter hypothesis destroys the required section.
example : Function.LeftInverse (bitProjection false false) (bitSection false false) := by
  decide
