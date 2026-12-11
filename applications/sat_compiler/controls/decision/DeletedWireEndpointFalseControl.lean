import OpenGraphExamples

open OpenGraphExamples AllocatedGraphNetwork OpenGraphNetwork SignedMatchingEscape

/-- Deliberately false: deletion of internal wire endpoints cannot be counted
again as a free Boolean wire choice. -/
theorem invalid_delete_internal_wire :
    partition (graphWeight badWires) (remaining badFamily 1 badDeletion) =
      openTensor badWires badDeletion := by
  rw [deleted_wire_actual_partition, deleted_wire_naive_tensor]
  decide
