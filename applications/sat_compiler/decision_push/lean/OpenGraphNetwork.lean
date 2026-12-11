import AllocatedGraphNetwork

/-!
# Exact open boundaries for the allocated signed graph compiler

Open deletion patterns are arbitrary on vertices that are not used by an
internal wire. The actual graph boundary signature equals the full contraction
of the correspondingly deleted local signatures. Nothing is assumed about
positivity, connectivity, planarity, or the values of those signatures.
-/
namespace OpenGraphNetwork

open AllocatedGraphNetwork SignedMatchingEscape SignedGraphGluing

/-- The actual retained graph vertices for an externally supplied deletion
pattern. A true bit deletes that vertex. -/
def remaining (C : Nat → Gadget) (n : Nat) (D : Nat → Bool) : List Nat :=
  (vertices C n).filter fun x => !D x

def openBlocks (C : Nat → Gadget) (n : Nat) (D : Nat → Bool) : List (List Nat) :=
  (blocks C n).map fun A => A.filter fun x => !D x

theorem openBlocks_flatten (C : Nat → Gadget) (n : Nat) (D : Nat → Bool) :
    (openBlocks C n D).flatten = remaining C n D := by
  simp only [openBlocks, remaining, vertices, List.filter_flatten]

theorem remaining_nodup (C : Nat → Gadget) (n : Nat) (D : Nat → Bool) :
    (remaining C n D).Nodup := (vertices_nodup C n).filter _

theorem openBlocks_cross_zero (C : Nat → Gadget) (n : Nat) (D : Nat → Bool) :
    (openBlocks C n D).Pairwise
      (fun A B => ∀ a ∈ A, ∀ b ∈ B, baseWeight C a b = 0) := by
  apply List.pairwise_map.mpr
  apply (blocks_cross_zero C n).imp
  intro A B hAB a ha b hb
  exact hAB a (List.mem_of_mem_filter ha) b (List.mem_of_mem_filter hb)

/-- Every old wire endpoint remains present after an external deletion that
is disjoint from the internal wiring. -/
theorem wires_present_after_deletion {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) (D : Nat → Bool)
    (hD : ∀ p ∈ localPorts W, D (address p) = false) :
    ∀ x ∈ ports (allocatedWires W), x ∈ remaining C n D := by
  intro x hx
  rw [allocated_ports] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact List.mem_filter.mpr ⟨address_present p, by simp [hD p hp]⟩

def openTerm {C : Nat → Gadget} {n : Nat} (D : Nat → Bool)
    (J : List (LocalWire C n)) : ℚ :=
  (J.map LocalWire.coefficient).prod *
    ((List.range n).map fun i => partition (C i).weight
      ((List.range (C i).size).filter fun x =>
        !D (tag i x) && decide (tag i x ∉ (localPorts J).map address))).prod

noncomputable def openTensor {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) (D : Nat → Bool) : ℚ :=
  ∑ a : Fin W.length → Bool, openTerm D (select W a)

/-- An open deletion minor of every actual allocated graph equals the full
Boolean-wire contraction of its original local signatures after deletion.
Disjointness from the wire endpoints is retained as an explicit hypothesis. -/
theorem allocated_open_graph_eq_tensor {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) (hports : (localPorts W).Nodup)
    (D : Nat → Bool) (hD : ∀ p ∈ localPorts W, D (address p) = false) :
    partition (graphWeight W) (remaining C n D) = openTensor W D := by
  rw [← openBlocks_flatten]
  rw [graphWeight, partition_assembled_blocks (baseWeight C) (baseWeight_symmetric C)
    (openBlocks C n D) (allocatedWires W)
    (by rw [openBlocks_flatten]; exact remaining_nodup C n D)
    (openBlocks_cross_zero C n D) (allocated_ports_nodup W hports)
    (by rw [openBlocks_flatten]; exact wires_present_after_deletion W D hD)]
  rw [openTensor, sum_select]
  simp only [allocatedWires, List.sublists'_map, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro J hJ
  change (J.map LocalWire.coefficient).prod * _ = openTerm D J
  unfold openTerm
  congr 1
  simp only [openBlocks, blocks, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hp := allocated_ports J
  dsimp [allocatedWires] at hp
  rw [hp, block, List.filter_filter, List.filter_map]
  simp only [Function.comp_def, Bool.and_comm]
  apply partition_rename _ _ _ (tag_injective i)
  intro a ha b hb
  exact baseWeight_same C i a b

/-- Selecting a sublist never introduces a socket absent from the external
boundary declaration. -/
theorem select_subset {α : Type*} (E : List α) (a : Fin E.length → Bool) :
    select E a ⊆ E := by
  induction E with
  | nil => simp [select]
  | cons e E ih =>
      intro x hx
      simp only [select] at hx
      split_ifs at hx with he
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem e (ih _ hx)
      · exact List.mem_cons_of_mem e (ih _ hx)

/-- A concrete open network: a finite dictionary program together with a
list of distinct unused sockets. Each external boundary assignment deletes
exactly the sockets whose associated bits are true. -/
structure Program where
  closed : AllocatedGraphNetwork.Program
  boundary : List (Socket (dictionaryFamily closed.cells) closed.cells.length)
  distinct : boundary.Nodup
  free : List.Disjoint boundary (localPorts closed.wires)

def Program.deletion (p : Program) (a : Fin p.boundary.length → Bool) (x : Nat) : Bool :=
  decide (x ∈ (select p.boundary a).map address)

def Program.signature (p : Program) (a : Fin p.boundary.length → Bool) : ℚ :=
  partition p.closed.weight
    (remaining (dictionaryFamily p.closed.cells) p.closed.cells.length (p.deletion a))

theorem Program.deletion_avoids_wires (p : Program) (a : Fin p.boundary.length → Bool) :
    ∀ q ∈ localPorts p.closed.wires, p.deletion a (address q) = false := by
  intro q hq
  apply decide_eq_false
  intro hx
  obtain ⟨r, hr, heq⟩ := List.mem_map.mp hx
  have hrq : r = q := address_injective _ _ heq
  subst r
  exact p.free (select_subset p.boundary a hr) hq

/-- Exact compilation of every open source program, on every external
Boolean boundary assignment. All internal wire states are still summed. -/
theorem Program.compile_signature (p : Program) (a : Fin p.boundary.length → Bool) :
    p.signature a = openTensor p.closed.wires (p.deletion a) :=
  allocated_open_graph_eq_tensor p.closed.wires p.closed.singleUse _
    (p.deletion_avoids_wires a)

/-- Closing two distinct free sockets preserves the legal single-use
interface. The endpoints may be on the same cell. -/
theorem close_singleUse {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) (hports : (localPorts W).Nodup)
    (e : LocalWire C n) (hne : e.left ≠ e.right)
    (hl : e.left ∉ localPorts W) (hr : e.right ∉ localPorts W) :
    (localPorts (e :: W)).Nodup := by
  change (e.left :: e.right :: localPorts W).Nodup
  simp [hne, hl, hr, hports]

def deleteTwo (D : Nat → Bool) (a b : Nat) (x : Nat) : Bool :=
  D x || decide (x = a) || decide (x = b)

theorem remaining_deleteTwo (C : Nat → Gadget) (n : Nat) (D : Nat → Bool) (a b : Nat) :
    remaining C n (deleteTwo D a b) = ((remaining C n D).erase a).erase b := by
  rw [((remaining_nodup C n D).erase a).erase_eq_filter,
    (remaining_nodup C n D).erase_eq_filter]
  unfold remaining
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro x hx
  cases hDx : D x <;> by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    simp [deleteTwo, hDx, hxa, hxb]

theorem deleteTwo_avoids_wires {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) (D : Nat → Bool)
    (hD : ∀ p ∈ localPorts W, D (address p) = false)
    (e : LocalWire C n) (hl : e.left ∉ localPorts W) (hr : e.right ∉ localPorts W) :
    ∀ p ∈ localPorts W,
      deleteTwo D (address e.left) (address e.right) (address p) = false := by
  intro p hp
  have hpl : address p ≠ address e.left := by
    intro h
    have he := address_injective C n h
    subst p
    exact hl hp
  have hpr : address p ≠ address e.right := by
    intro h
    have he := address_injective C n h
    subst p
    exact hr hp
  simp [deleteTwo, hD p hp, hpl, hpr]

/-- Closing two genuinely free ports is exactly the binary deletion trace.
The left side is the actual graph after adding its new wire. The two terms
on the right are the fully contracted old open network with neither endpoint
or both endpoints deleted. Signed coefficients and within-cell closing are
permitted. No acyclicity hypothesis is used. -/
theorem close_two_ports {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) (hports : (localPorts W).Nodup)
    (e : LocalWire C n) (hne : e.left ≠ e.right)
    (hl : e.left ∉ localPorts W) (hr : e.right ∉ localPorts W)
    (D : Nat → Bool) (hD : ∀ p ∈ localPorts W, D (address p) = false)
    (hDl : D (address e.left) = false) (hDr : D (address e.right) = false) :
    partition (graphWeight (e :: W)) (remaining C n D) =
      openTensor W D + e.coefficient *
        openTensor W (deleteTwo D (address e.left) (address e.right)) := by
  have han : address e.left ≠ address e.right := by
    intro h
    exact hne (address_injective C n h)
  have hleft : address e.left ∈ remaining C n D :=
    List.mem_filter.mpr ⟨address_present e.left, by simp [hDl]⟩
  have hright : address e.right ∈ remaining C n D :=
    List.mem_filter.mpr ⟨address_present e.right, by simp [hDr]⟩
  change partition (addEdge (graphWeight W) (address e.left) (address e.right)
    e.coefficient) (remaining C n D) = _
  rw [partition_addEdge (graphWeight W)
    (applyWires_symmetric (baseWeight C) (baseWeight_symmetric C) (allocatedWires W))
    (address e.left) (address e.right) e.coefficient (remaining C n D)
    han (remaining_nodup C n D) hleft hright]
  rw [← remaining_deleteTwo]
  rw [allocated_open_graph_eq_tensor W hports D hD,
    allocated_open_graph_eq_tensor W hports _ (deleteTwo_avoids_wires W D hD e hl hr)]

/-- A unit closing wire performs exactly a sum over its one shared Boolean
index, rather than two independently selectable endpoint bits. -/
theorem close_two_unit_trace {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) (hports : (localPorts W).Nodup)
    (e : LocalWire C n) (hne : e.left ≠ e.right)
    (hl : e.left ∉ localPorts W) (hr : e.right ∉ localPorts W)
    (hc : e.coefficient = 1)
    (D : Nat → Bool) (hD : ∀ p ∈ localPorts W, D (address p) = false)
    (hDl : D (address e.left) = false) (hDr : D (address e.right) = false) :
    partition (graphWeight (e :: W)) (remaining C n D) =
      ∑ b : Bool, openTensor W
        (if b then deleteTwo D (address e.left) (address e.right) else D) := by
  rw [close_two_ports W hports e hne hl hr D hD hDl hDr, hc, one_mul,
    Fintype.sum_bool]
  simp [add_comm]


end OpenGraphNetwork
