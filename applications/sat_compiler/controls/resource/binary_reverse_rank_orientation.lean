import BinaryControls

/- Expected semantic rejection: reversing the proved comparison sets a forced
positive unit false. -/
example : ResourcePush.BinaryControls.wrongDirection 0 = true := by
  decide
