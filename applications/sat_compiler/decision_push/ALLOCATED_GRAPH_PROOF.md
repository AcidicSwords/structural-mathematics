# Actual allocation of finite signed matching networks

## Result

`AllocatedGraphNetwork.allocated_graph_eq_fullTensor` constructs an actual
finite rational weighted graph for every finite local gadget family and every
port-disjoint typed wiring. Its weighted matching partition equals the full
independent Boolean-wire contraction. The graph/tensor equality is derived;
it is not a field of the input program or an assumed realization certificate.

`AllocatedGraphNetwork.Program.compile_correct` specializes this construction
to a finite list from the already verified dictionary: isolated zero, EQ2,
NEQ2, signed EQ4, OR1, OR2 and OR3. The program stores its cell list, typed wires,
and proof that no socket is used twice. Every socket identifies both a cell
and one of its actual local vertices. Wires may connect distinct vertices of
one cell and may form arbitrary cycles. Existing base edges and wire weights
are added, rather than treating the two descriptions as different matchings.

This is a general graph-realization layer. It does not identify the previous
all-CNF nested tensor expression with a source-generated `Program`. That
source-to-wiring construction and its reindexing theorem remain explicit work.

## Construction and proof

A gadget contains a size, a rational symmetric weight function and its symmetry
proof. Its local vertices are `0,...,size-1`. Cell `i`, local vertex `x`, receives
address `Nat.pair i x`. Injectivity of the pairing proves uniqueness within each
cell and disjointness between different cells. The global base weight decodes
both addresses: weights from one cell are copied exactly, and weights between
different cells are zero.

`partition_rename` proves the change of names directly from the weighted
matching recurrence. Pairing a list head with each possible partner commutes
with the injection; erasing the chosen partner commutes with the same
injection. Thus every original matching contribution retains its weight and
multiplicity. `block_signature` applies this fact after any specified global
boundary deletion.

A socket has dependent type `Σ i : Fin n, Fin (C i).size`. Therefore its
allocated address is present in the actual vertex list by construction.
Mapping socket endpoints to global wire endpoints preserves the single-use
condition. The existing graph-gluing theorem can consequently be applied with
all global disjointness, symmetry, cross-weight-zero, and presence premises
proved from the allocator.

The resulting graph partition first becomes the sum over all selected wire
sublists. For each selected wire, both endpoints are deleted from the base
graph, its coefficient is multiplied once, and the remaining independent cell
partitions multiply. Local deletion signatures are then renamed back to the
original gadget tables.

`sum_select` proves that this sublist sum is exactly a sum over all functions
`Fin W.length → Bool`. Its induction uses the head-bit/tail-function
equivalence, with false selecting no head wire and true selecting it. The
proof retains multiplicities even for a repeated list element; the separate
single-use condition supplies the graph law. The final theorem therefore sums
all physical wire states, without restricting to equal or paired inputs.

## Actual graph and data bounds

For a general family, the allocated vertex-list length equals the sum of the
local sizes. With `m` dictionary cells, each size is at most six, so:

- actual vertices: at most `6m`;
- wires: `2 |W| ≤ |V|`, hence at most `3m`;
- every typed socket address: less than `(m+7)^2`;
- explicit directed adjacency table, including zero entries: exactly `|V|²`
  entries, hence at most `36m²`.

`Program.edgeTable_entry` proves that an entry is present exactly when its two
vertices are present and its coefficient is the assembled graph weight.
These are bounds on constructed data, not a matching-evaluation algorithm.

Arbitrary rational wire coefficients remain part of the source input. Their
bit lengths cannot be ignored merely because the number of entries is small.
For the SAT-target choice of unit wires, the proof is stronger: single socket
use means each assembled edge has either its base weight or its base weight
plus one. All twelve-times-scaled base weights lie in
`{-24,-12,-1,0,2,12}`. Consequently the exact assembled alphabet is contained in

`{-24,-12,-1,0,2,11,12,14,24} / 12`.

Thus unit-wired dictionary programs have fixed coefficient bit sizes and
polynomially bounded address bit sizes. The explicit table has a polynomial
bit-size bound under any ordinary fixed binary encoding. The formal files
prove the finite alphabet, entry, address and cardinal bounds separately;
they do not assert a physical Turing-machine runtime theorem for the constructor
or for partition evaluation.

## Executed examples and rejected control

`AllocatedGraphExamples` proves two actual graph computations:

1. Closing the two ports of an EQ2 edge by a unit wire adds to the existing
   edge, yielding partition exactly two. This preserves the two values of an
   unused Boolean variable.
2. Closing the four external ports of signed EQ4 by two distinct within-cell
   wires yields partition exactly two, while retaining the six-vertex signed
   cancellation mechanism.

Both examples separately prove unit-wire eligibility and their corresponding
full-tensor value through the general compiler theorem.

The invalid interface has one three-vertex edgeless cell and unit wires 0–1
and 0–2. Socket zero is consumed twice. Its actual graph partition is zero,
whereas the unrestricted naive tensor expansion is one: selecting both wires
incorrectly deletes the shared vertex only once. These two values and the
failed single-use condition are positive Lean theorems. The attempted equality
without single-use is a separate false control; Lean rejects it because
`decide` proves the resulting proposition `0 = 1` false.

## Verification and remaining scope

Both sources compile against the exact previously audited `SATFormal.olean`
whose source SHA256 is
`7a45f18ec5754fd2c296fa1d1259512f44ab372aa0f05738eec21cf72252979f`.
The audit checks all 49 public theorem endpoints: 40 general allocation and
program theorems, plus 9 example/control-support theorems. The transitive axiom
union is exactly `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, custom
axiom or native evaluator is used. The source hashes, execution times and
proper negative-control rejection are in `verification_receipt.json`.

The all-CNF source-to-program map must still construct the concrete typed
wiring for the source copy, literal transport and clause-carry indices and
prove that its full Boolean-wire contraction is the existing `wordNetwork`.
The present theorem removes generic allocation, renaming and Boolean-wire
multiplicity from the hypotheses of that future map. It does not supply the
remaining source-specific equality, a polynomial exact nonzero readout, or an
unrestricted P versus NP separation.

## Open boundaries and exact two-port closing

The separate `OpenGraphNetwork` continuation keeps an external deletion
predicate `D` on actual graph vertices. It requires `D` to be false at every
internal wire endpoint. Each base block is filtered by `D`; disjointness and
zero cross weights survive filtering, and typed-wire presence follows from
this explicit requirement. The generic graph-gluing theorem then yields the
product of those filtered local signatures. Injective renaming and the same
Boolean-choice/sublist theorem produce `allocated_open_graph_eq_tensor`.

`OpenGraphNetwork.Program` stores a finite dictionary program plus a list of
distinct external sockets disjoint from all internal wire endpoints. An
external Boolean assignment selects exactly the sockets to delete. The
`select_subset` lemma and address injectivity prove that this deletion cannot
remove an internal wire endpoint. Consequently `Program.compile_signature`
holds for every external assignment and sums every internal wire state.

For two distinct free sockets `u,v` retained by `D`, adding one new wire of
weight `c` preserves the single-use interface. The old graph edge-insertion
identity, applied to the actual externally filtered graph, gives

`Z_new(D) = T_old(D) + c T_old(D ∪ {u,v})`.

Here `T_old` is the full old internal-wire contraction. The deleted-list
identity is proved using duplicate-free erasure, and the union deletion is
proved to remain disjoint from all old wire endpoints. With `c=1`,
`close_two_unit_trace` rewrites this as a sum over one shared Boolean wire
index. It does not introduce two independent endpoint choices. The endpoints
may lie on the same cell, and the new wire may close a cycle or add to an
existing edge.

`OpenGraphExamples.openEquality_signature` checks the entire externally
parameterized EQ2 signature on its actual allocated graph. A second exact
counterexample shows why external/internal disjointness cannot be dropped:
an otherwise edgeless two-vertex cell has one unit internal wire, and the
invalid external deletion removes both its endpoints. The actual graph is
empty, so its partition is one. The naive open tensor counts the empty graph
once for each internal wire selection and gives two. Both values are Lean
proved; the attempted unrestricted equality is rejected by `decide` as
`1 = 2`.

These two open modules contribute 16 further audited public endpoints, for
65 graph-allocation/open-composition endpoints across four modules in total.
Their separate receipt is `open_verification_receipt.json`; both controls
are semantic rejections, not elaboration errors. The source-specific CNF
syntax-to-wiring translation remains separate. The open signature and closing
laws provide the semantics needed to prove that future recursive translator,
without an assumed graph/tensor equivalence at its boundaries.
