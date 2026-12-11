import AllocatedGraphExamples

open AllocatedGraphNetwork AllocatedGraphExamples SignedMatchingEscape

/-- Deliberately false: permitting one socket in two physical wires breaks
this factorization, even for a three-vertex graph with unit wires. -/
theorem invalid_drop_singleUse :
    partition (graphWeight badWires) (vertices badFamily 1) = fullTensor badWires := by
  rw [reused_socket_actual_partition, reused_socket_naive_tensor]
  decide
