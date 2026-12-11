import ResourceControls

/- Expected semantic rejection: both target rows only have resource false.
ResourceControls.resource_injectivity_is_necessary proves the source matching,
all local edges of the collapsing map, and the target obstruction. -/
example : ∃ f : Bool → Bool, Function.Injective f ∧ ∀ b, f b = false := by
  decide
