# Independent total-cost and source-adversary review

## Conclusion and required correction

The comparator implements the proved guard relation: every useful common-row
resource and every lost-coverage row enters one tagged allocation; all required
source guards are checked; reservations have actual empty-guard witnesses;
and the allocation is jointly injective. The sparse pivot search omits only
targets missing a required row. No semantic defect was found in this review.

The quadratic bound on **comparator acquisitions** is correct. The same
quadratic bound is **not an unconditional worst-case bit-time bound for the
current Python containers**. `prune_candidates` caches pairs in a Python
dictionary keyed by complete `GuardState` pairs. A layer can have `C_i²` cache
entries, and a worst-case dictionary lookup can inspect that many entries.
The keys contain deterministic integer/tuple hashes of fixed output width;
there is no proved collision-free or expected-time assumption here.

A safe conservative statement for the present finite implementation is

`O(N^6 * (1 + sum_i C_i^4 + T))`,

under the bit-operation accounting below. Keep `sum_i C_i²` as the exact
acquisition/event bound. A bounded-key trie or deterministic balanced search
tree would recover `poly(N) * (1 + sum_i C_i² + T)`, since `log C_i ≤ N`.
That is an implementation variant, not what the frozen code currently uses.
The reported event counters must not be relabelled machine ticks.

## Size convention and finite-operation hypotheses

For one source frame, take

`N = 2 + sum over source clauses (1 + sum over literals (1 + bitlength(abs(lit))))`.

Separators/signs are included. The new versioned signed-hexadecimal source
encoding has linear length in this bit measure. A larger existing unary
encoding also satisfies all bounds. Assume finite built-in integer/tuple/list/dictionary data
in the documented grammar; arbitrary Python objects with user-defined equality
or iterators are outside this finite-input model. The initial review identified
integer-to-decimal conversion as a possible input-totality failure. A concrete
20,001-bit-label case reproduced it, and the new source binding now uses full
signed hexadecimal tokens without changing interpreter limits. The dedicated
source-binding regression verifies both compiler routes and direct frames.

Numbers of atoms, pins, positive blocks, resources, explicit negative edges,
and owned exterior candidates are each at most N. Ownership makes the total
number of live candidates and minimal guards in one state at most N; it is
not N for every cell independently. Block/resource IDs are bounded ordinal
indices. Source labels have at most N bits. Guard, coverage, selected-prefix,
and blocked masks have at most N bits: the shifts use pin/block positions,
never raw source labels.

Thus a state, complete prefix witness, or retained direct certificate has
`O(N²)` bits. A direct certificate has at most N matched nodes and, across its
resource nodes, at most N source-guard obligations. All compatibility-edge
proofs temporarily acquired for one pair can have `O(N³)` bits.

The estimates charge integer hashing/comparison, bitwise operations, sorting,
source rereads, source encoding, certificate/output copying, and reconstruction.
A local dictionary with at most `N²` entries is charged even for worst-case
collisions. Memory indices/pointers and execution counters also have `O(N)`
bits: there are at most `2^p` distinct actual prefixes at any cut, `p ≤ N`, and
the named polynomial work per pair does not change that logarithmic bound.
These are conventional bit-operation/container bounds, not a constructed
Cook-machine `SourceTrace`.

## Conservative local bounds

| Work | Safe bit-operation upper bound | Reason |
| --- | --- | --- |
| Greedy structural acquisition plus frame/interface verification | `O(N^6)` | At most N obstruction rounds, each with `O(N³)` triples; each explicit edge lookup may scan N colliding entries and compare N-bit labels. All component/clique/source scans are smaller. |
| One `source_prefix`, or one skip/take transition including minimization | `O(N^4)` | At most N candidates, at most `N²` guard-minimality comparisons, N-bit masks, and only polynomial-size local maps/sorts. |
| One fresh `acquire_domination`, excluding the layer cache lookup | `O(N^6)` | At most `N²` resource/reservation pairs, at most `N³` augmenting-path edge visits under a loose dense-graph bound, and local maps of size at most `N²` with keys of at most N bits. |
| One direct certificate check, including source rereads through its public wrapper | `O(N^6)` | Full source-state reacquisition, all tagged-domain/injection checks, all actual guard witnesses, and polynomial local membership operations. |
| One terminal matching call plus receipt check and source reconstruction | `O(N^6)` | Actual residual construction, source clique acquisition, augmenting paths/Hall readout, source-label reconstruction, and final full-source satisfaction checks. |

These bounds are intentionally loose. For example, if `a_b` and `b_b` count
the two states' common-row guards, the total guard-containment trials across
all resource pairs are bounded by `sum_b a_b*b_b ≤ N²`. The implementation's
matching has at most N nodes on each side. Cubic graph-event descriptions are
therefore compatible with the table above, but they omit bit and container
costs unless supplemented as shown.

`source_hash` must also be charged. SHA-256 consumes the full signed-hexadecimal
encoding; conversion and byte copying are charged. Source validity is not based
on assuming this digest injective: the public source-bound readers also compare
and reacquire complete source/frame data.

## Layer, receipt, and total accounting

Let `W_0=1`, `W_i` be retained width, `C_i` the distinct regenerated candidates,
`E_i` the recorded safe transitions, and T the number of actual matching calls,
including a failed or successful initial probe. Then

`E_i ≤ 2*W_(i-1)`, `W_i ≤ C_i ≤ E_i`, and
`sum_i E_i ≤ 2*(1 + sum_i C_i)`.

The groups in `prune_candidates` partition the previously processed candidates.
For each new candidate, the initial survivor scan has at most C comparisons;
the subsequent scans of old groups together have at most C comparisons.
Thus even the number of calls to `compare`, not just cache misses, is `O(C²)`.
There are at most `C²` acquired pair certificates. Group-list appends and member
remapping have `O(C²)` logical work before dictionary costs.

For the actual pair cache, however, `O(C²)` calls times `O(C²)` collision probes
times `O(N²)` full-key work gives `O(N²*C⁴)`. Fresh pair acquisition contributes
`O(N^6*C²)`. Other layer dictionaries contain only `O(C)` state keys; their
worst-case collision/grouping costs are no larger than this quartic envelope.
Candidate generation may use a previous layer wider than the current distinct
candidate set, but the displayed sum over transitions charges that earlier
width; it is not silently replaced by the smaller current C.

No cross-layer pair cache is retained. The automaton stores all layers and
transitions, but accesses each layer's dictionaries separately. Hence the sum
of layerwise fourth powers is sufficient; a global squared-sum penalty is
unnecessary. Matched-edge certificates contain only the chosen injection, not
all searched graph edges. An unshared finite encoding of the produced receipt
has size `O(N² * (1 + sum_i C_i + T))`; layer cache space is
`O(N²*C_i² + N³)`, in addition to the accumulated automaton.

The reader regenerates source states, every safe transition, and each direct
mapping. It does not rerun failed pair searches. For a genuine produced receipt,
its worst-case container overhead is covered by
`O(N^6 * (1 + sum_i C_i² + T))`, hence by the combined quartic bound. Terminal
outcome membership/duplicate checks are also covered because T is at most the
terminal width plus the optional probe. For an arbitrary supplied receipt of
length L, the reader's cost must instead be stated as polynomial in `N+L`:
malformed oversized integers or collections are not bounded merely by the
legitimate source's N.

For the outer occurrence compiler, use the total encoding of the actually
constructed/reduced component sources. The retained occurrence constructor
has polynomial output size (a coarse `O(N_original³)` bit bound suffices).
Substituting that size and summing component schedules retains a polynomial
factor in the original input. This does not supply a polynomial bound on
the frontier schedule itself.

`AcquisitionBudget.lean` remains valid and conditional. Its hypotheses require
actual segments of one fixed machine and a globally bounded sum of credits.
Neither the corrected container estimate nor the named Python counters
constructs those machine traces or gives a universal polynomial frontier budget.

## Equality-chain adversary: valid adapter, distinct proof levels

For `m ≥ 1`, direct inspection of `equality_chain_source`, the retained occurrence
constructor, and `reduce_constructed_target` supports the following written
source-adapter argument:

1. There are `4m` source atoms and `7m−1` two-literal clauses. Each atom has one
   positive occurrence and at least two negative occurrences. The reduced
   exclusion graph is a disjoint union of stars: one positive-occurrence center
   per original atom, attached to all its negative occurrences. There are
   `14m−2` reduced atoms.
2. Positive source clauses occur first, so the centers are indices `1..4m`.
   Lexicographic induced-P3 acquisition removes each center with its first two
   remaining leaves. Other stars are disjoint; leftover leaves become isolated.
   This gives `4m` packed paths and `12m` pins, with all centers before leaves.
3. Every reduced atom has both polarities, so the initial pure scan has no move.
   Source/full-incidence connectivity follows from the connected equality chain.
   The first `2m` positive rows contain only centers and have no exterior
   candidate, so no primitive reservation can replace their lost coverage.
4. At the center cut, each center blocks two private future leaf coordinates.
   Choose every other x bit freely, fix intervening x bits false, and set y=x.
   These are `2^ceil(m/2)` actual source models. Their selected centers give
   distinct blocker masks, each of size `4m`.
5. A replacement chain must preserve coverage of those original positive rows
   and can only shrink future-blocked masks. To cover every row while lying
   below one displayed model mask, a representative must choose exactly that
   model's centers: a wrong or additional center contributes private leaves
   absent from the model mask. Shared skip/take updates preserve this inclusion.
   Distinct displayed models therefore require distinct retained states at
   the cut.

This argument is mathematically consistent with the inspected source adapter.
The general antichain/cardinality theorem is kernel checked in
`ContinuationSignatures.lean`. **There is no kernel theorem here quantifying
the particular occurrence constructor/greedy packing/center coordinates over
all m.** That universal adapter step is the written argument above, supported
by executable coordinate checks for `m=1,2,3,4,6,8`.

Actual raw frontiers were normally acquired only for `m=1,2`; the separate
`m=3` diagnostic is historical evidence. The formula `3^(2m)` for measured
raw cut width is not proved for all m by this argument. The proved abstract
lower bound and written source adaptation establish the weaker required
`2^ceil(m/2)` obstruction. It is exponential in m and superpolynomial in the
standard source encoding (`O(m log m)` bits), not a claim of `2^Ω(N)` in that
bit-length convention.

The source binary receiver handles this family before occurrence translation.
The obstruction remains a limit of the raw shared-suffix frontier, and is not
a SAT decision lower bound or an obstruction to that stronger receiver.
