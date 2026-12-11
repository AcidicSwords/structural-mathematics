import ResourceControls

/- Expected semantic rejection: remap and reservation are individually injective
on singleton domains, but their tagged union collides on the same resource. -/
example : Function.Injective
    (Sum.elim (fun _ : Unit => (false : Bool)) (fun _ : Unit => (false : Bool))) := by
  decide
