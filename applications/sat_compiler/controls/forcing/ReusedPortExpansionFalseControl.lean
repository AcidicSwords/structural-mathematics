import SignedGraphGluing

open SignedMatchingEscape SignedGraphGluing

/-- Reusing vertex zero in two wires makes the naive subset expansion false.
The actual three-vertex graph has no perfect matching, while selecting both
wires in the unguarded expansion deletes all three vertices and contributes one. -/
example : partition (applyWires (fun _ _ => 0) [⟨0, 1, 1⟩, ⟨0, 2, 1⟩]) [0, 1, 2] =
    boundaryExpansion (fun _ _ => 0) [0, 1, 2] [⟨0, 1, 1⟩, ⟨0, 2, 1⟩] := by
  have hz : partition (applyWires (fun _ _ => 0) [⟨0, 1, 1⟩, ⟨0, 2, 1⟩]) [0, 1, 2] = 0 := by
    norm_num [partition, applyWires, addEdge, List.erase]
  have ho : boundaryExpansion (fun _ _ => 0) [0, 1, 2] [⟨0, 1, 1⟩, ⟨0, 2, 1⟩] = 1 := by
    norm_num [boundaryExpansion, List.sublists', deleteWires, partition, List.erase]
  rw [hz, ho]
  decide
