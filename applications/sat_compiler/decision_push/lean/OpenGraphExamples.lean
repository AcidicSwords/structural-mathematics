import OpenGraphNetwork

namespace OpenGraphExamples
open AllocatedGraphNetwork SignedMatchingEscape

private def cells : List Primitive := [.eq2]
private def socket (i : Fin 2) : Socket (dictionaryFamily cells) 1 := ⟨0, i⟩
private def base : AllocatedGraphNetwork.Program := ⟨cells, [], by decide⟩

def openEquality : OpenGraphNetwork.Program :=
  ⟨base, [socket 0, socket 1], by decide, by simp [base, localPorts]⟩

/-- The explicitly allocated open graph retains the entire EQ2 boundary
signature, not only its closed scalar partition. -/
theorem openEquality_signature (x y : Bool) :
    openEquality.signature ![x, y] = if x == y then 1 else 0 := by
  change partition (graphWeight ([] : List (LocalWire (dictionaryFamily cells) 1)))
    (OpenGraphNetwork.remaining (dictionaryFamily cells) 1
      (fun v => decide (v ∈ (select [socket 0, socket 1] ![x, y]).map address))) = _
  cases x <;> cases y <;>
    norm_num [OpenGraphNetwork.Program.signature, OpenGraphNetwork.Program.deletion,
      openEquality, base, cells, socket, OpenGraphNetwork.remaining,
      AllocatedGraphNetwork.Program.weight, graphWeight, vertices, blocks, block,
      dictionaryFamily, Primitive.gadget, baseWeight, allocatedWires, allocatedWire,
      address, tag, select, SignedGraphGluing.applyWires, SignedGraphGluing.addEdge,
      SignedClauseGadgets.edge, partition, List.erase, Nat.pair, Nat.unpair,
      List.range_succ]

/-- A deliberately invalid deletion pattern: both endpoints of an internal
wire are declared externally deleted. This is excluded by Program.free. -/
def badFamily (_ : Nat) : Gadget := ⟨2, fun _ _ => 0, fun _ _ => rfl⟩
def badSocket (i : Fin 2) : Socket badFamily 1 := ⟨0, i⟩
def badWires : List (LocalWire badFamily 1) := [⟨badSocket 0, badSocket 1, 1⟩]
def badDeletion (_ : Nat) : Bool := true

theorem deleted_wire_actual_partition :
    partition (graphWeight badWires) (OpenGraphNetwork.remaining badFamily 1 badDeletion) = 1 := by
  simp [OpenGraphNetwork.remaining, badDeletion, partition]

theorem deleted_wire_naive_tensor : OpenGraphNetwork.openTensor badWires badDeletion = 2 := by
  rw [OpenGraphNetwork.openTensor, sum_select]
  norm_num [badWires, badSocket, badFamily, badDeletion, OpenGraphNetwork.openTerm,
    localPorts, address, tag, partition, List.range_succ, List.sublists'_cons]

end OpenGraphExamples
