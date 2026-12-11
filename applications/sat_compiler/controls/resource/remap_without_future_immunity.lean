import ResourceControls

/- Expected semantic rejection: the only reservation guard contains the future
selected atom.  Its availability at the empty suffix does not suffice. -/
example : ResourcePush.Guards.Available ResourcePush.Controls.futureBlocked {0} := by
  decide
