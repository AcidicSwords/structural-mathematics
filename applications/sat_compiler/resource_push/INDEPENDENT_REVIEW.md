# Independent source-contract review

## Conclusion and reviewed snapshot

The reviewed guard frontier, binary-source receiver, and compiler dispatch agree
with the relevant formal contracts. I found no source-existence or reconstruction
defect in the inspected paths. The review includes targeted executable checks
whose truth tables evaluate signed clauses directly, plus corruption checks at
the public readers. `review_guard_checks.json` records their successful results
and hashes the exact implementation files and `AcquisitionBudget.lean` inspected.

This review does not identify Python event counters with Lean machine ticks. It
does not claim exact model counting or preservation of an arbitrary additional
goal. Those conclusions are absent from the implemented API and from the new
formal source endpoints.

## Complete source acquisition and covered rows

`acquire_frame` reparses the declared source, checks distinct actual pins,
reconstructs every exterior component, and checks that each such component is a
clique. The source parser checks disjoint positive-block ownership and loopless
negative edges. `verify_frame` reacquires the complete frame and compares it
with the receipt, rather than trusting its stored candidates or resource labels.

Every owned exterior atom is included in `frame.candidates`, with its actual
block, resource, atom identity, and complete pin-neighbor mask. `source_prefix`
scans the complete list, removes candidates blocked by the actual selected
prefix, intersects guards with the remaining pins, and removes covered rows.
It also checks actual prefix safety and reacquires coverage and blocked pins.
The resulting sparse table omits empty cells, while a surviving empty guard is
the integer zero inside a nonempty guard family. These two cases are correctly
distinct.

The recurrence in `transition_options` erases the next pin, removes guards
containing a selected pin, normalizes surviving guards, updates coverage and
blocked pins, and deletes newly covered rows. This matches
`compact_source_transition_exact`. The reader independently regenerates the
source successors with `source_prefix`; it does not verify the producer merely
by rerunning the producer's recurrence.

An extra review control removes an actual candidate that duplicates another
candidate's guard in the same cell. The normalized key therefore stays equal.
The reader still rejects the incomplete witness list. This specifically checks
source completeness beyond checking only the normalized family.

Unowned source atoms can occur in exclusions and the pin set. The existence
receiver may set unused exterior atoms false. The targeted nontransitivity and
future-reservation cases include unowned atoms; their direct Boolean-model
checks agree with the certificates. The review does not extend this omission
to counting, where unowned coordinates can contribute multiplicity.

## Resource injection and reservations

The source of a direct certificate is `first`, and the retained target is
`second`. The required blocked-set inclusion is correctly oriented:
`second.future_blocked` must be contained in `first.future_blocked`.

`left_domain` contains exactly the tagged union of:

1. Every resource having an actual source guard in a row uncovered by both
   states.
2. Every row covered by the source state and uncovered by the target state.

The tags remain part of the matching domain. `_verify_domination` requires the
entire ordered left domain, distinct right resources across both tags, all
common-row source guard obligations, containment of each target guard in its
source guard, and actual source atoms witnessing both guards. A reservation
requires an actual target atom with the empty guard. It cannot reserve a cell
that merely happens to be available before future pins are selected.

The producer's sparse compatibility search is sound and complete for this
certificate relation: a useful source resource has at least one common-row
guard. Any compatible target resource must occur in every row where such a
guard is demanded. Restricting the search to the target resources of one such
row therefore omits only impossible compatibility edges. Reservation edges are
similarly restricted to their demanded row. Augmenting paths find a covering
injection in this acquired finite graph; inability to find one simply prevents
that proposed pruning step.

Targeted checks reject a reservation whose only witness is threatened by an
unprocessed pin, and reject a case in which a remapped row and a reservation
would need the same resource. Direct truth tables show why each rejected
certificate would be unsafe.

## Primitive certificates really are nontransitive

The following actual source provides a concrete distinction between semantic
simulation and the primitive certificate syntax:

```
Positive block: (1, 2, 3)
Exclusions:    (1, 6), (5, 6), (4, 3)
Pins:          (1, 4, 5, 6)
Cut:           after the first three pins
A selects {5}; B selects {1}; C selects {4}.
```

All three are actual safe prefixes of the same checked source frame. At this
cut, A and B block future pin 6; C does not. A has two possible exterior
resources for the positive block. B has already covered that block. C has only
the exterior witness 2.

There is a primitive certificate A→B, with an empty allocation domain. There is
a primitive certificate B→C, reserving the empty-guard witness 2. There is no
primitive certificate A→C: both useful source resources would have to map to
the sole target resource containing 2. The complete compatibility graph has
two left resource nodes and neighborhood `{0}`, an explicit Hall deficit.
C→B also fails the required blocked-set inclusion.

Feeding the candidate order B, A, C to `prune_candidates` keeps B and C. It
refuses to remove B because A, already mapped to B, has no direct certificate
to C. The full source frame, three prefix witnesses, both valid certificate
matchings, and the failed compatibility graph/Hall witness are recorded in the
JSON receipt.

The review additionally constructs a fully source-regenerated automaton with
A mapped directly to B. Replacing that map with B's certificate to C is
rejected by `verify_frontier`. Removing A's map entry is also rejected. Thus
the check reaches the complete reader, not only the local comparator.

The general implementation follows the same rule: a retained target can be
removed only after every candidate mapped to it receives its own direct
certificate to the proposed replacement. The reader requires one direct map
for every regenerated candidate and requires every target to be actually
retained. No primitive-transitivity assumption is used.

## Terminal matching, goals, and counts

At a terminal cut every nonempty cell family must be `(0,)`. The terminal
residual chooses an actual available source atom for each block/resource cell.
Ownership and the exterior clique partition justify using one such atom per
cell for the matching existence problem. Selected pins and the actual matching
witness are then combined, and the full source formula is checked again.

Positive receipts require the reconstructed source assignment. Negative
frontier receipts require a verified matching rejection for every retained
terminal state. The zero-pin matching probe is used only as a positive shortcut;
its failure is not accepted as a negative source certificate.

An independently evaluated source has equal terminal guard keys but fixed-pin
fiber sizes two and one. Requiring one exterior atom to be true distinguishes
the fibers as well. The implementation neither accepts such an extra goal nor
returns these fibers' cardinalities. The `equality_merges` and frontier-state
statistics count execution events, not source models. A requested goal must be
part of the input source or have a separate preservation theorem.

## Compiler composition and the binary-source branch

The general branch constructs the occurrence target, performs the checked
reductions, applies source-bound pure substitution, decomposes the full clause
incidence source, and invokes the resource frontier on every necessary
component. The reader requires both `trace.source` and `trace.effective_source`
to equal the actual reduced source, preventing an unrequested strengthening.
Component witnesses must use disjoint variables. Any verified rejected
component rejects the conjunction; a positive result requires all components
and the full reverse lift to the original formula.

The new default dispatch recognizes original clauses of length at most two
before the occurrence translation. `binary_source.py` acquires both actual
implication edges per binary clause, handles units by repeating their literal,
and treats an empty clause explicitly. The producer computes reflexive
reachability by BFS. The reader independently computes the complete closure by
a bitset Warshall recurrence and checks the entire source implication list.

The rank formula is `m * predecessor_count + minimum_SCC_member`, with
`m = 2 * number_of_atoms`. The reader reacquires these ranks. A positive receipt
must have no mutually reachable opposite literals and must satisfy the actual
source assignment. A negative receipt supplies two actual opposite-literal
paths; the reader checks every path edge against the source graph. The binary
mode cannot be substituted for a nonbinary input or mislabelled as the legacy
profile mode.

Targeted tests cover empty formulas/clauses, units, tautologies, duplicate
literals, large signed atom labels, and nonbinary formulas that still traverse
the occurrence branch. The equality-chain adverse family at parameter 16 is
handled by the actual binary-source branch with zero retained frontier states.
Its earlier raw-frontier obstruction remains a limitation of that intermediate
representation, not an obstruction to the composed compiler after this pass.

## Review of `AcquisitionBudget.lean`

The amortized theorem is a valid telescoping argument over natural costs and
nonnegative potentials. Its local premise is

`cost(i) + potential(i+1) ≤ potential(i) + credit(i)`.

The final potential is retained in the telescoped inequality before being
dropped by nonnegativity. The initial potential and the **sum of all credits**
are globally bounded. A polynomial credit for each step is not substituted for
a polynomial total credit. The exponential-count, constant-step-cost control
demonstrates this distinction.

`SourceTrace` additionally fixes one Cook machine M. Its initial configuration
is `M.start word`, each charged interval is an actual `M.run (cost i)` segment,
and its final state is the correct encoded SAT decision. Segment composition
therefore identifies the ledger sum with a genuine execution of that same
machine. The polynomial conclusion also requires polynomial bounds on initial
potential and total credit for every input word. The converse constructs a
single-interval trace from an already polynomial, correct machine.

The resulting P-versus-NP equivalence is not based on short abstract proof
objects or an uncharged oracle. Even if the trace family itself is chosen
noncomputably as proof evidence, its segment equations establish that the fixed
uniform machine actually halts correctly within the stated bound. Conversely,
these equations cannot be obtained merely by naming Python event counters.

No `SourceTrace` for the Python compiler is constructed in this continuation,
and no polynomial global potential/credit bound for all nonbinary source
instances is supplied. Accordingly this theorem is an exact conditional
interface and reformulation, not a proved runtime bound for the prototype or a
resolution of P versus NP.
