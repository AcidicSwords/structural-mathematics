import AllocatedGraphNetwork

namespace AllocatedGraphExamples

open AllocatedGraphNetwork SignedMatchingEscape

private def freeCells : List Primitive := [.eq2]
private def freeSocket (i : Fin 2) : Socket (dictionaryFamily freeCells) 1 :=
  ⟨0, i⟩
private def freeWire : LocalWire (dictionaryFamily freeCells) 1 :=
  ⟨freeSocket 0, freeSocket 1, 1⟩

def freeVariable : Program :=
  ⟨freeCells, [freeWire], by decide⟩

theorem freeVariable_unitWires : freeVariable.UnitWires := by
  change ∀ e ∈ [freeWire], e.coefficient = 1
  intro e he
  rw [List.mem_singleton] at he
  subst e
  rfl

/-- Closing both ports of one equality edge adds to its existing edge.  The
actual graph has partition two, accounting for both values of a free variable. -/
theorem freeVariable_partition :
    partition freeVariable.weight freeVariable.vertexList = 2 := by
  change partition (graphWeight [freeWire]) (vertices (dictionaryFamily freeCells) 1) = 2
  norm_num [freeVariable, freeCells, freeWire, freeSocket, Program.weight,
    Program.vertexList, graphWeight, vertices, blocks, block, dictionaryFamily,
    Primitive.gadget, baseWeight, allocatedWires, allocatedWire, address, tag,
    SignedGraphGluing.applyWires, SignedGraphGluing.addEdge,
    SignedClauseGadgets.edge, partition, List.erase, Nat.pair, Nat.unpair, List.range_succ]

theorem freeVariable_tensor : freeVariable.tensor = 2 := by
  rw [← Program.compile_correct, freeVariable_partition]

private def copyCells : List Primitive := [.eq4]
private def copySocket (i : Fin 6) : Socket (dictionaryFamily copyCells) 1 :=
  ⟨0, i⟩
private def copyWires : List (LocalWire (dictionaryFamily copyCells) 1) :=
  [⟨copySocket 0, copySocket 1, 1⟩, ⟨copySocket 2, copySocket 3, 1⟩]

def closedEquality : Program :=
  ⟨copyCells, copyWires, by decide⟩

theorem closedEquality_unitWires : closedEquality.UnitWires := by
  change ∀ e ∈ copyWires, e.coefficient = 1
  intro e he
  simp only [copyWires, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> rfl

/-- A signed EQ4 cell closed by two within-cell wires evaluates exactly to
2.  It retains the internal cancellation mechanism of the actual six-vertex
matching graph while correctly counting the two consistent wire states. -/
theorem closedEquality_partition :
    partition closedEquality.weight closedEquality.vertexList = 2 := by
  change partition (graphWeight copyWires) (vertices (dictionaryFamily copyCells) 1) = 2
  norm_num [closedEquality, copyCells, copyWires, copySocket, Program.weight,
    Program.vertexList, graphWeight, vertices, blocks, block, dictionaryFamily,
    Primitive.gadget, baseWeight, allocatedWires, allocatedWire, address, tag,
    SignedGraphGluing.applyWires, SignedGraphGluing.addEdge,
    normalizedWeight, weight, partition, List.erase, Nat.pair, Nat.unpair, List.range_succ]

theorem closedEquality_tensor : closedEquality.tensor = 2 := by
  rw [← Program.compile_correct, closedEquality_partition]

/-- A concrete invalid interface used only to test the single-use hypothesis.
The center socket is consumed twice.  It cannot inhabit Program.singleUse. -/
def badFamily (_i : Nat) : Gadget := ⟨3, fun _ _ => 0, fun _ _ => rfl⟩
def badSocket (i : Fin 3) : Socket badFamily 1 := ⟨0, i⟩
def badWires : List (LocalWire badFamily 1) :=
  [⟨badSocket 0, badSocket 1, 1⟩, ⟨badSocket 0, badSocket 2, 1⟩]

theorem reused_socket_not_singleUse : ¬ (localPorts badWires).Nodup := by decide

theorem reused_socket_actual_partition :
    partition (graphWeight badWires) (vertices badFamily 1) = 0 := by
  norm_num [badWires, badSocket, badFamily, graphWeight, vertices, blocks,
    block, baseWeight, allocatedWires, allocatedWire, address, tag,
    SignedGraphGluing.applyWires, SignedGraphGluing.addEdge,
    partition, List.erase, Nat.pair, Nat.unpair, List.range_succ]

theorem reused_socket_naive_tensor : fullTensor badWires = 1 := by
  rw [fullTensor, sum_select]
  norm_num [badWires, badSocket, badFamily, tensorTerm, localPorts,
    address, tag, SignedGraphGluing.ports, partition, List.erase,
    Nat.pair, Nat.unpair, List.range_succ, List.sublists'_cons]


end AllocatedGraphExamples
