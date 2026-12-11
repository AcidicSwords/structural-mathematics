import BinaryControls

/- Expected semantic rejection: the two opposite units create both actual
source implication directions. -/
example : ResourcePush.BinaryImplication.NoContradiction
    (fun a b => ResourcePush.BinaryControls.universalTable a b = true)
    (@ResourcePush.BinaryImplication.literalOpposite 1) := by
  decide
