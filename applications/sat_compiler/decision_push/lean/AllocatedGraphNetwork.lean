import SATFormal
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Nodup

/-!
# Actual disjoint allocation of arbitrary finite signed matching networks

The allocator tags each local vertex by its cell index, constructs its global
weight table and adds typed wires.  Disjointness, source-weight transport and
vertex presence are proved from that construction.  The only interface premise
is that a local socket is used at most once.  No graph-partition equality is
assumed.  These are finite construction and semantic theorems, not runtime
bounds for evaluating a signed partition.
-/
namespace AllocatedGraphNetwork

open SignedMatchingEscape SignedGraphGluing

structure Gadget where
  size : Nat
  weight : Nat → Nat → ℚ
  symmetric : ∀ a b, weight a b = weight b a

def tag (cell vertex : Nat) : Nat := Nat.pair cell vertex

theorem tag_injective (cell : Nat) : Function.Injective (tag cell) := by
  intro a b h
  exact (Nat.pair_eq_pair.mp h).2

theorem tags_distinct {i j a b : Nat} (h : i ≠ j) : tag i a ≠ tag j b := by
  intro heq
  exact h (Nat.pair_eq_pair.mp heq).1

private theorem erase_map_injective (f : Nat → Nat) (hf : Function.Injective f)
    (rest : List Nat) (b : Nat) :
    (rest.map f).erase (f b) = (rest.erase b).map f := by
  induction rest with
  | nil => simp
  | cons x xs ih =>
      by_cases hxb : x = b
      · subst x; simp
      · have hfx : f x ≠ f b := fun h => hxb (hf h)
        simp [hxb, hfx, ih]

/-- Relabeling is proved directly from the matching recurrence, including all
partner choices and their multiplicities. -/
theorem partition_rename (w w' : Nat → Nat → ℚ) (f : Nat → Nat)
    (hf : Function.Injective f) (V : List Nat)
    (hw : ∀ a ∈ V, ∀ b ∈ V, w' (f a) (f b) = w a b) :
    partition w' (V.map f) = partition w V := by
  induction V using WellFounded.induction (measure List.length).wf with
  | h V ih =>
      cases V with
      | nil => simp [partition]
      | cons a rest =>
          simp only [List.map_cons, partition, List.map_map, Function.comp_def]
          congr 1
          apply List.map_congr_left
          intro b hb
          rw [hw a (by simp) b (by simp [hb])]
          have herase := erase_map_injective f hf rest b
          rw [herase]
          congr 1
          apply ih (rest.erase b) (Nat.lt_succ_of_le List.length_erase_le)
          intro x hx y hy
          exact hw x (by simp [List.mem_of_mem_erase hx]) y
            (by simp [List.mem_of_mem_erase hy])

def block (C : Nat → Gadget) (i : Nat) : List Nat :=
  (List.range (C i).size).map (tag i)

def blocks (C : Nat → Gadget) (n : Nat) : List (List Nat) :=
  (List.range n).map (block C)

def vertices (C : Nat → Gadget) (n : Nat) : List Nat := (blocks C n).flatten

def baseWeight (C : Nat → Gadget) (a b : Nat) : ℚ :=
  if (Nat.unpair a).1 = (Nat.unpair b).1 then
    (C (Nat.unpair a).1).weight (Nat.unpair a).2 (Nat.unpair b).2 else 0

@[simp] theorem baseWeight_same (C : Nat → Gadget) (i a b : Nat) :
    baseWeight C (tag i a) (tag i b) = (C i).weight a b := by
  simp [baseWeight, tag, Nat.unpair_pair]

@[simp] theorem baseWeight_other (C : Nat → Gadget) (i j a b : Nat) (h : i ≠ j) :
    baseWeight C (tag i a) (tag j b) = 0 := by
  simp [baseWeight, tag, Nat.unpair_pair, h]

theorem baseWeight_symmetric (C : Nat → Gadget) (a b : Nat) :
    baseWeight C a b = baseWeight C b a := by
  unfold baseWeight
  by_cases h : (Nat.unpair a).1 = (Nat.unpair b).1
  · simp only [h, ↓reduceIte]
    exact (C (Nat.unpair b).1).symmetric _ _
  · simp [h, Ne.symm h]

theorem block_nodup (C : Nat → Gadget) (i : Nat) : (block C i).Nodup := by
  exact (List.nodup_range (n := (C i).size)).map (tag_injective i)

theorem blocks_cross_zero (C : Nat → Gadget) (n : Nat) :
    (blocks C n).Pairwise (fun A B => ∀ a ∈ A, ∀ b ∈ B, baseWeight C a b = 0) := by
  apply List.pairwise_map.mpr
  apply (List.nodup_range (n := n)).imp
  intro i j hij a ha b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  exact baseWeight_other C i j x y hij

theorem vertices_nodup (C : Nat → Gadget) (n : Nat) : (vertices C n).Nodup := by
  unfold vertices
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatten]
  constructor
  · intro A hA
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
    exact block_nodup C i
  · apply List.pairwise_map.mpr
    apply (List.nodup_range (n := n)).imp
    intro i j hij a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact tags_distinct hij

/-- The allocated graph has exactly the sum of the local vertex counts. -/
theorem vertex_count (C : Nat → Gadget) (n : Nat) :
    (vertices C n).length = ((List.range n).map fun i => (C i).size).sum := by
  simp [vertices, blocks, block, List.length_flatten, List.map_map, Function.comp_def]

/-- Every local deletion signature is preserved by the actual allocation. -/
theorem block_signature (C : Nat → Gadget) (i : Nat) (deleted : Nat → Bool) :
    partition (baseWeight C) ((block C i).filter fun v => !deleted v) =
      partition (C i).weight
        ((List.range (C i).size).filter fun v => !deleted (tag i v)) := by
  rw [block, List.filter_map]
  apply partition_rename _ _ _ (tag_injective i)
  intro a ha b hb
  exact baseWeight_same C i a b

abbrev Socket (C : Nat → Gadget) (n : Nat) := Σ i : Fin n, Fin (C i.val).size

def address {C : Nat → Gadget} {n : Nat} (p : Socket C n) : Nat := tag p.1.val p.2.val

theorem address_injective (C : Nat → Gadget) (n : Nat) :
    Function.Injective (@address C n) := by
  intro a b hab
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  have h := Nat.pair_eq_pair.mp hab
  have hij : i = j := Fin.ext h.1
  subst j
  have hxy : x = y := Fin.ext h.2
  subst y
  rfl

theorem address_present {C : Nat → Gadget} {n : Nat} (p : Socket C n) :
    address p ∈ vertices C n := by
  apply List.mem_flatten.mpr
  refine ⟨block C p.1.val, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨p.1.val, List.mem_range.mpr p.1.isLt, rfl⟩
  · exact List.mem_map.mpr ⟨p.2.val, List.mem_range.mpr p.2.isLt, rfl⟩

structure LocalWire (C : Nat → Gadget) (n : Nat) where
  left : Socket C n
  right : Socket C n
  coefficient : ℚ
  deriving DecidableEq

def localPorts {C : Nat → Gadget} {n : Nat} (W : List (LocalWire C n)) : List (Socket C n) :=
  W.flatMap fun e => [e.left, e.right]

def allocatedWire {C : Nat → Gadget} {n : Nat} (e : LocalWire C n) : Wire :=
  ⟨address e.left, address e.right, e.coefficient⟩

def allocatedWires {C : Nat → Gadget} {n : Nat} (W : List (LocalWire C n)) : List Wire :=
  W.map allocatedWire

theorem allocated_ports {C : Nat → Gadget} {n : Nat} (W : List (LocalWire C n)) :
    ports (allocatedWires W) = (localPorts W).map address := by
  induction W with
  | nil => rfl
  | cons e W ih =>
      change address e.left :: address e.right :: ports (allocatedWires W) =
        address e.left :: address e.right :: (localPorts W).map address
      rw [ih]

theorem allocated_ports_nodup {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) (h : (localPorts W).Nodup) :
    (ports (allocatedWires W)).Nodup := by
  rw [allocated_ports]
  exact h.map (address_injective C n)

theorem allocated_ports_present {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) :
    ∀ x ∈ ports (allocatedWires W), x ∈ vertices C n := by
  intro x hx
  rw [allocated_ports] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact address_present p

/-- Actual graph construction: disjoint allocated local weight tables plus
exactly the supplied wire edges.  Existing edges have their weights added. -/
def graphWeight {C : Nat → Gadget} {n : Nat} (W : List (LocalWire C n)) : Nat → Nat → ℚ :=
  applyWires (baseWeight C) (allocatedWires W)

/-- A universal finite graph representation theorem.  The right side uses
only original local weight tables and the selected local sockets.  All global
allocation/gluing hypotheses are theorems of the construction; the hypothesis
left to the caller is exactly single use of each local port. -/
theorem allocated_graph_partition {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) (hports : (localPorts W).Nodup) :
    partition (graphWeight W) (vertices C n) =
      ((allocatedWires W).sublists'.map fun J =>
        (J.map Wire.coefficient).prod *
          ((List.range n).map fun i => partition (C i).weight
            ((List.range (C i).size).filter fun x => tag i x ∉ ports J)).prod).sum := by
  rw [graphWeight, vertices,
    partition_assembled_blocks (baseWeight C) (baseWeight_symmetric C)
      (blocks C n) (allocatedWires W) (vertices_nodup C n) (blocks_cross_zero C n)
      (allocated_ports_nodup W hports) (allocated_ports_present W)]
  congr 1
  apply List.map_congr_left
  intro J hJ
  congr 1
  simp only [blocks, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  simpa using block_signature C i (fun x => decide (x ∈ ports J))

/-- Choose a sublist using one independent Boolean for each wire position.
The construction preserves list order and selection multiplicity. -/
def select {α : Type*} : (W : List α) → (Fin W.length → Bool) → List α
  | [], _ => []
  | e :: W, a => if a 0 then e :: select W (fun i => a i.succ)
      else select W (fun i => a i.succ)

/-- Full Boolean assignment enumeration equals the sublist enumeration,
including multiplicities; this needs no distinctness assumption on the list. -/
theorem sum_select {α : Type*} (W : List α) (F : List α → ℚ) :
    (∑ a : Fin W.length → Bool, F (select W a)) =
      (W.sublists'.map F).sum := by
  induction W generalizing F with
  | nil => simp [select]
  | cons e W ih =>
      change (∑ a : Fin (W.length + 1) → Bool, F (select (e :: W) a)) = _
      rw [← (Fin.consEquiv (fun _ : Fin (W.length + 1) => Bool)).sum_comp
        (fun a => F (select (e :: W) a))]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fin.consEquiv_apply, select, Fin.cons_zero, Fin.cons_succ,
        ↓reduceIte, Bool.false_eq_true]
      rw [ih (fun J => F (e :: J)), ih F]
      simp [List.sublists'_cons, List.map_map, Function.comp_def, add_comm]

/-- Local full-port tensor contraction.  Each wire position supplies an
independent Boolean deletion decision, with no paired-domain restriction. -/
def tensorTerm {C : Nat → Gadget} {n : Nat} (J : List (LocalWire C n)) : ℚ :=
  (J.map LocalWire.coefficient).prod *
    ((List.range n).map fun i => partition (C i).weight
      ((List.range (C i).size).filter fun x =>
        tag i x ∉ (localPorts J).map address)).prod

noncomputable def fullTensor {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) : ℚ :=
  ∑ a : Fin W.length → Bool, tensorTerm (select W a)

/-- Exact allocated graph = full Boolean-wire tensor theorem.  This theorem
constructs and proves the global graph side, rather than assuming an equality
between a graph and a tensor.  Cycles, disconnected blocks, signed weights,
unused local vertices, and a pre-existing edge between wire endpoints are all
permitted.  Every selected physical wire is counted exactly once. -/
theorem allocated_graph_eq_fullTensor {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) (hports : (localPorts W).Nodup) :
    partition (graphWeight W) (vertices C n) = fullTensor W := by
  rw [fullTensor, sum_select, allocated_graph_partition W hports]
  simp only [allocatedWires, List.sublists'_map, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro J hJ
  change (J.map LocalWire.coefficient).prod * _ = tensorTerm J
  unfold tensorTerm
  have hp := allocated_ports J
  dsimp [allocatedWires] at hp
  rw [hp]

/-- The Boolean contraction has exactly 2^w summands.  This is a size
identity, not an assertion that those summands must be enumerated by every
possible evaluator. -/
theorem fullTensor_state_count {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) :
    Fintype.card (Fin W.length → Bool) = 2 ^ W.length := by
  simp


/-- A uniform local vertex bound gives a bound on the actual allocated vertex
list, not merely an unrelated accounting function. -/
theorem vertex_count_bound (C : Nat → Gadget) (n B : Nat)
    (hB : ∀ i < n, (C i).size ≤ B) : (vertices C n).length ≤ n * B := by
  rw [vertex_count]
  calc
    _ ≤ ((List.range n).map fun _ => B).sum :=
      List.sum_le_sum (fun i hi => hB i (List.mem_range.mp hi))
    _ = n * B := by simp

theorem local_ports_length {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) : (localPorts W).length = 2 * W.length := by
  induction W with
  | nil => rfl
  | cons e W ih =>
      simp only [localPorts, List.flatMap_cons, List.cons_append, List.nil_append,
        List.length_cons] at *
      omega

/-- Single socket use bounds the number of wires by half the actual vertex
count.  No assumptions on connectedness or the absence of cycles are used. -/
theorem wire_count_bound {C : Nat → Gadget} {n : Nat}
    (W : List (LocalWire C n)) (hports : (localPorts W).Nodup) :
    2 * W.length ≤ (vertices C n).length := by
  have h := (allocated_ports_nodup W hports).length_le_of_subset
    (allocated_ports_present W)
  simpa only [allocated_ports, List.length_map, local_ports_length] using h

/-- The explicit numeric addresses have polynomial magnitude under a bound
on local sizes.  Encoding those addresses does not require exponentially many
bits.  This does not bound the matching-partition evaluation cost. -/
theorem address_bound {C : Nat → Gadget} {n : Nat}
    (B : Nat) (hB : ∀ i < n, (C i).size ≤ B) (p : Socket C n) :
    address p < (n + B + 1) ^ 2 := by
  have hi := p.1.isLt
  have hx := p.2.isLt
  have hs := hB p.1.val hi
  dsimp [address, tag, Nat.pair]
  split_ifs <;> nlinarith [Nat.zero_le p.1.val, Nat.zero_le p.2.val,
    Nat.mul_self_le_mul_self (show p.1.val ≤ n by omega),
    Nat.mul_self_le_mul_self (show p.2.val ≤ B by omega)]

open SignedClauseGadgets

/-- A finite source language of exactly the concrete signed matching gadgets
already verified in the SAT dictionary. -/
inductive Primitive where
  | zero | eq2 | neq2 | eq4 | or1 | or2 | or3
  deriving DecidableEq

def Primitive.gadget : Primitive → Gadget
  | .zero => ⟨1, fun _ _ => 0, fun _ _ => rfl⟩
  | .eq2 => ⟨2, edge 0 1 1, edge_symmetric 0 1 1⟩
  | .neq2 => ⟨3, neq2Weight, fun a b => by
      simp only [neq2Weight, edge_symmetric]⟩
  | .eq4 => ⟨6, normalizedWeight, normalizedWeight_symmetric⟩
  | .or1 => ⟨2, or1Weight, fun _ _ => rfl⟩
  | .or2 => ⟨4, or2Weight, or2Weight_symmetric⟩
  | .or3 => ⟨6, or3Weight, or3Weight_symmetric⟩

theorem Primitive.size_bound (g : Primitive) : g.gadget.size ≤ 6 := by
  cases g <;> decide

def dictionaryFamily (cells : List Primitive) (i : Nat) : Gadget :=
  (cells.getD i .zero).gadget

/-- A finite, typed network syntax.  Socket addresses are derived from the
source cell list; proofs guarantee that no socket is consumed by two wires.
Different sockets on the same cell may be connected, so cycles and self-gluing
are available.  No desired partition or Boolean answer appears in this syntax. -/
structure Program where
  cells : List Primitive
  wires : List (LocalWire (dictionaryFamily cells) cells.length)
  singleUse : (localPorts wires).Nodup

def Program.vertexList (p : Program) : List Nat :=
  vertices (dictionaryFamily p.cells) p.cells.length

def Program.weight (p : Program) : Nat → Nat → ℚ := graphWeight p.wires

noncomputable def Program.tensor (p : Program) : ℚ := fullTensor p.wires

/-- Actual finite program compilation is exact on all independent physical
wire states.  The source-to-program translation is a separate obligation. -/
theorem Program.compile_correct (p : Program) :
    partition p.weight p.vertexList = p.tensor :=
  allocated_graph_eq_fullTensor p.wires p.singleUse

theorem Program.vertex_bound (p : Program) : p.vertexList.length ≤ 6 * p.cells.length := by
  simpa [Program.vertexList, Nat.mul_comm] using
    vertex_count_bound (dictionaryFamily p.cells) p.cells.length 6
      (fun _ _ => Primitive.size_bound _)

theorem Program.wire_bound (p : Program) : 2 * p.wires.length ≤ 6 * p.cells.length := by
  exact (wire_count_bound p.wires p.singleUse).trans p.vertex_bound

theorem Program.address_bound (p : Program)
    (s : Socket (dictionaryFamily p.cells) p.cells.length) :
    address s < (p.cells.length + 7) ^ 2 := by
  have h := AllocatedGraphNetwork.address_bound (C := dictionaryFamily p.cells)
    (n := p.cells.length) 6 (fun _ _ => Primitive.size_bound _) s
  convert h using 1


/-- An explicit finite table of all directed adjacency entries, including
zeros.  Its number of entries is polynomial in the number of cells.  General rational
wire coefficient bit sizes are separate source parameters; no matching value
is computed during construction. -/
def Program.edgeTable (p : Program) : List (Nat × Nat × ℚ) :=
  p.vertexList.flatMap fun a => p.vertexList.map fun b => (a, b, p.weight a b)

theorem Program.edgeTable_entry (p : Program) (a b : Nat) (q : ℚ) :
    (a, b, q) ∈ p.edgeTable ↔ a ∈ p.vertexList ∧ b ∈ p.vertexList ∧ q = p.weight a b := by
  simp only [Program.edgeTable, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨hx, hy, rfl⟩
  · rintro ⟨ha, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl, rfl, rfl⟩

theorem Program.edgeTable_length (p : Program) :
    p.edgeTable.length = p.vertexList.length ^ 2 := by
  simp [Program.edgeTable, List.length_flatMap, Nat.pow_two]

/-- The explicit adjacency representation has at most 36m² entries for m
local dictionary cells.  Rational coefficient bit sizes are separate input
parameters; this is not a physical Turing-machine runtime theorem. -/
theorem Program.edgeTable_bound (p : Program) :
    p.edgeTable.length ≤ 36 * p.cells.length ^ 2 := by
  rw [Program.edgeTable_length]
  have h := Nat.mul_self_le_mul_self p.vertex_bound
  nlinarith


/-- If a vertex is unused by every wire, its row of edge weights is unchanged. -/
theorem applyWires_at_unused (w : Nat → Nat → ℚ) (W : List Wire) (a b : Nat)
    (ha : a ∉ ports W) : applyWires w W a b = w a b := by
  induction W with
  | nil => rfl
  | cons e W ih =>
      have hleft : a ≠ e.left := by intro h; apply ha; simp [ports, h]
      have hright : a ≠ e.right := by intro h; apply ha; simp [ports, h]
      have htail : a ∉ ports W := by
        intro h
        apply ha
        change a ∈ e.left :: e.right :: ports W
        simp [h]
      simp [applyWires, addEdge, hleft, hright, ih htail]

/-- Unit wires at a single-use interface add either zero or one to each
undirected edge.  In particular no large coefficient is hidden by the edge
count bound.  Existing base edges and within-cell wires are included. -/
theorem unitWires_weight_cases (w : Nat → Nat → ℚ) (W : List Wire)
    (hports : (ports W).Nodup) (hunit : ∀ e ∈ W, e.coefficient = 1) (a b : Nat) :
    applyWires w W a b = w a b ∨ applyWires w W a b = w a b + 1 := by
  induction W with
  | nil => exact Or.inl rfl
  | cons e W ih =>
      change (e.left :: e.right :: ports W).Nodup at hports
      have hl := (List.nodup_cons.mp hports).1
      have hr := List.nodup_cons.mp (List.nodup_cons.mp hports).2
      have hu := hunit e (by simp)
      have hut : ∀ e' ∈ W, e'.coefficient = 1 :=
        fun e' he' => hunit e' (by simp [he'])
      by_cases hedge : (a = e.left ∧ b = e.right) ∨ (a = e.right ∧ b = e.left)
      · have ha : a ∉ ports W := by
          rcases hedge with h | h
          · rw [h.1]
            intro hm
            exact hl (by simp [hm])
          · rw [h.1]
            exact hr.1
        right
        simp [applyWires, addEdge, hedge, hu, applyWires_at_unused w W a b ha]
      · simpa [applyWires, addEdge, hedge] using ih hr.2 hut

def Program.UnitWires (p : Program) : Prop := ∀ e ∈ p.wires, e.coefficient = 1

theorem Program.unit_weight_cases (p : Program) (hunit : p.UnitWires) (a b : Nat) :
    p.weight a b = baseWeight (dictionaryFamily p.cells) a b ∨
      p.weight a b = baseWeight (dictionaryFamily p.cells) a b + 1 := by
  apply unitWires_weight_cases _ _ (allocated_ports_nodup p.wires p.singleUse)
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact hunit e' he'

/-- Multiplying a dictionary edge weight by twelve gives one of these six
fixed integers.  This is a finite exact coefficient-bit statement. -/
def basePalette : Finset ℚ := {-24, -12, -1, 0, 2, 12}

theorem Primitive.scaled_weight_palette (g : Primitive)
    (a b : Fin g.gadget.size) : 12 * g.gadget.weight a.val b.val ∈ basePalette := by
  cases g <;> fin_cases a <;> fin_cases b <;>
    norm_num [Primitive.gadget, basePalette, SignedClauseGadgets.edge,
      SignedClauseGadgets.or1Weight, SignedClauseGadgets.or2Weight,
      SignedClauseGadgets.or3Weight, SignedClauseGadgets.neq2Weight,
      SignedMatchingEscape.normalizedWeight, SignedMatchingEscape.weight]

/-- The fixed integer alphabet for twelve times an assembled edge with unit
wires.  A rational output weight is exactly one listed integer divided by 12. -/
def assembledPalette : Finset ℚ := basePalette ∪ (basePalette.image fun q => q + 12)

theorem Program.base_weight_palette (p : Program) (a b : Nat)
    (ha : a ∈ p.vertexList) (hb : b ∈ p.vertexList) :
    12 * baseWeight (dictionaryFamily p.cells) a b ∈ basePalette := by
  obtain ⟨A, hA, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨B, hB, hb⟩ := List.mem_flatten.mp hb
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  by_cases hij : i = j
  · subst j
    rw [baseWeight_same]
    exact Primitive.scaled_weight_palette (p.cells.getD i .zero)
      ⟨x, List.mem_range.mp hx⟩ ⟨y, List.mem_range.mp hy⟩
  · rw [baseWeight_other _ _ _ _ _ hij]
    norm_num [basePalette]

/-- Together with the vertex, address and explicit-table bounds, unit wires
give a true polynomial description-size bound for the finite dictionary: the
edge coefficients belong to a fixed finite rational alphabet.  This statement
does not assert a physical runtime bound or efficient partition evaluation. -/
theorem Program.unit_weight_palette (p : Program) (hunit : p.UnitWires)
    (a b : Nat) (ha : a ∈ p.vertexList) (hb : b ∈ p.vertexList) :
    12 * p.weight a b ∈ assembledPalette := by
  have hbase := p.base_weight_palette a b ha hb
  rcases p.unit_weight_cases hunit a b with heq | heq
  · rw [heq]
    exact Finset.mem_union_left _ hbase
  · rw [heq, mul_add, mul_one]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hbase, rfl⟩)

theorem Program.unit_edgeTable_palette (p : Program) (hunit : p.UnitWires)
    (a b : Nat) (q : ℚ) (hentry : (a, b, q) ∈ p.edgeTable) :
    12 * q ∈ assembledPalette := by
  obtain ⟨ha, hb, rfl⟩ := (p.edgeTable_entry a b q).mp hentry
  exact p.unit_weight_palette hunit a b ha hb


/-- Explicit fixed output alphabet for twelve times a unit-wired edge. -/
theorem assembledPalette_exact :
    assembledPalette = {-24, -12, -1, 0, 2, 11, 12, 14, 24} := by
  norm_num [assembledPalette, basePalette, Finset.image_insert, Finset.image_singleton]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto


end AllocatedGraphNetwork
