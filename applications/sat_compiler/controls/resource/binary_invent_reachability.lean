import BinaryControls

/- Expected semantic rejection: adding both directions creates a false conflict;
the required positive-to-negative path is absent from the actual source. -/
example : ResourcePush.BinaryImplication.tableCheck ResourcePush.BinaryControls.unitFormula
    ResourcePush.BinaryControls.universalTable ResourcePush.BinaryControls.directPaths = true := by
  decide
