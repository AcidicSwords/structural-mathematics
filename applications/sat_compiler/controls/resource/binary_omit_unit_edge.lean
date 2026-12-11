import BinaryControls

/- Expected semantic rejection: an identity-only table omits the source unit
implication from the negative literal to its forced positive literal. -/
example : ResourcePush.BinaryImplication.tableCheck ResourcePush.BinaryControls.unitFormula
    ResourcePush.BinaryControls.identityTable ResourcePush.BinaryControls.noPaths = true := by
  decide
