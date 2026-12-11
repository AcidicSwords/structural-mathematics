import ExactCountSpectrum

open SignedTensorAssembly ResolutionNext.ExactCountSpectrum

/-- False: a zero residue at a fixed modulus does not imply no models. -/
example : (modelCount (threshold 2 3) % 3 = 0 → modelCount (threshold 2 3) = 0) := by
  decide
