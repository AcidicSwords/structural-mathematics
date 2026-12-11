> Research-stage review. This records independent inspection of the modular sources. The integrated complete-source replay and current scope are recorded in [the report](../CURRENT_RESEARCH.md) and [the receipt](../evidence/current/consolidation_receipt.json).

# Exact signed graph composition, including cyclic interfaces

`SignedGraphGluing.lean` derives composition identities from
`SignedMatchingEscape.partition`, the actual rational weighted pairing
recurrence. No factorization, receiver, permutation-invariance, or gluing axiom
is assumed. Existing stable source files were not changed.

## 1. Independent blocks

If every weight joining a vertex of `A` to a vertex of `B` is zero, then

\[
Z_w(A\mathbin{++}B)=Z_w(A)Z_w(B).
\]

`partition_append_of_no_cross` proves this by expanding the first vertex,
discarding zero cross-edge contributions, and inducting on the remaining list.
`partition_flatten_of_no_cross` extends it to any finite list of base blocks.

## 2. Edge insertion inside an arbitrary component

Let `addEdge w u v c` add `c` to both orientations of the undirected edge
between distinct vertices `u,v`. On any duplicate-free vertex list containing
both endpoints,

\[
Z_{w+cE_{uv}}(V)
=Z_w(V)+cZ_w(V\setminus\{u,v\}).
\]

`partition_addEdge` proves this with arbitrary endpoint positions. The old edge
weight may already be nonzero. The graph may already be connected, and inserting
the edge may create cycles. The public statement preserves the symmetric-weight
hypothesis needed for ordinary undirected graph semantics.

The proof first derives a generic recurrence for a deletion minor. A requested
deletion minor is zero when a requested vertex is absent. When the head vertex
is not in the deletion set, the minor expands over partners exactly as the
original partition does. This permits induction without assuming that the
partition is invariant under reordering.

## 3. One bridge

For duplicate-free disjoint lists `A,B`, endpoints `u ∈ A`, `v ∈ B`, and all
cross weights zero except the weight `c` on `u-v`,

\[
Z_w(A\mathbin{++}B)
=Z_w(A)Z_w(B)
+cZ_w(A\setminus\{u\})Z_w(B\setminus\{v\}).
\]

`partition_one_bridge` covers arbitrary endpoint positions. It removes the
bridge weight, factors the independent blocks, and reinserts the bridge using
the proved edge-insertion identity. The unit-weight version requested initially
is the case `c = 1`.

## 4. Every finite interface with distinct ports

A `Wire` stores two endpoint labels and a rational coefficient. `ports W` lists
all endpoints. `applyWires w W` adds every wire to the original weight function.
`deleteWires V J` deletes the endpoints of the selected wires `J`.

If `V` has no duplicate vertices, all wire endpoints are present, and
`ports W` has no duplicates, then

\[
Z_{w+\sum_{e\in W}c_eE_e}(V)
=\sum_{J\subseteq W}
 \left(\prod_{e\in J}c_e\right)
 Z_w\!\left(V\setminus\operatorname{ports}(J)\right).
\]

`partition_applyWires` proves this exact expansion. The formal sum uses
`List.sublists'`, which enumerates the selected sublists of the wire list. Port
distinctness rules out repeated wires as well as repeated endpoint use.
`boundaryExpansion_cons` derives the include/exclude recurrence directly from
that enumeration. Repeated use of the actual edge-insertion theorem then proves
the expansion. No planarity or acyclicity hypothesis occurs.

## 5. Full graph-to-tensor interface theorem

Let the base graph consist of independent vertex blocks `A₁,…,Aₖ`. The
concatenated block list must have no duplicate vertices, and cross-block base
weights must be zero. Add any port-disjoint wire family whose endpoints occur
in those blocks. Then

\[
Z_{\mathrm{assembled}}
=\sum_{J\subseteq W}
 \left(\prod_{e\in J}c_e\right)
 \prod_{i=1}^k
 Z_w\!\left(A_i\setminus\operatorname{ports}(J)\right).
\]

`partition_assembled_blocks` proves this formula. Its local factors are actual
weighted graph deletion signatures. The factorization of each residual term is
derived using `deleteWires_eq_filter` and
`partition_deleted_blocks`; it is not a supplied representation contract.
This is the exact finite interface composition law needed to connect certified
local signed graph gadgets to a cyclic tensor network.

## Verification and computational scope

The source and audit compile under the recovered Lean 4.36.0 environment. All
principal theorem dependency reports contain only `propext`,
`Classical.choice`, and `Quot.sound`.

`SignedGraphGluingAudit.lean` also checks concrete controls: closing a connected
four-vertex path into a cycle changes its partition from one to two; increasing
an existing edge weight is handled correctly; and three independent edge blocks
joined cyclically produce matching value two both by actual pairing enumeration
and by the eight-term interface expansion.

These are exact representation and composition results. The explicit expansion
has one term per wire subset, hence exponentially many terms in general. A
polynomial graph construction does not turn this identity into a polynomial
algorithm for the resulting signed partition. Any compiler or readout claim
must account separately for construction, coefficient bit sizes, and evaluation.
