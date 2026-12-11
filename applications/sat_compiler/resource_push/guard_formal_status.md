# Checked finite guard representation: proof inventory and hypotheses

## Build status

`GuardAlgebra.lean` and `GuardSource.lean` compile under the pinned Lean executable
with `-DwarningAsError=true`. They import the previously checked `SATFormal`
development, directly or through `ResourceRemapping`.

The two modules contain 78 named theorems: 28 in the guard algebra and 50 in the
source bridge, including finite positive controls. `GuardAxiomAudit.lean` prints
the axiom dependencies of all 78. Every entry uses only the existing standard
Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. There are no admitted
proofs, additional axioms, or native decision calls in these modules.

Evidence is in `evidence/GuardAlgebra.log`, `evidence/GuardSource.log`,
`evidence/GuardAxiomAudit.log`, and `evidence/guard_endpoint_inventory.json`.

## Finite algebra

`ResourcePush.Guards.Family n` is a finite set of finite subsets of `Fin n`.
`normalize` retains inclusion-minimal source guards. The proofs establish:

- Every retained guard was in the source family; every original guard contains
  a retained guard; the retained family is an antichain.
- `Available G S := ∃ g ∈ G, Disjoint g S` is preserved exactly by normalization
  for every suffix, including the empty suffix and empty family.
- `Refines B A := ∀ g ∈ A, ∃ h ∈ B, h ⊆ g` is equivalent to availability
  implication for every suffix. If the target guards lie in `remaining`, it is
  already equivalent to implication for all suffixes contained in `remaining`.
- Equal all-suffix availability functions have equal normalized guard families.
- Removing a pin and selecting a pin commute exactly with normalization.
  Selecting a pin removes all guards containing it, then erases the pin from
  surviving guards. Both operations preserve `Refines`.
- Refinement and availability implication compose through any finite action list.

Main endpoints are `available_normalize`, `refines_iff_available`,
`refines_iff_available_within`, `normalize_eq_iff_available`, `normalize_skip`,
`normalize_take`, and `refines_run`.

## Source acquisition and exact incidence

`GuardSource.candidates` scans every atom in an actual positive block that has
the requested exterior resource label and is currently available. `raw` maps
each such atom to its source neighbors among the remaining pins. `guards`
normalizes that complete family. Candidate omission is not a premise or an
allowed optimization.

`retained_guard_has_source_witness` recovers an actual source atom, its block
membership, its resource label, its current availability, and equality of its
source neighbor guard with the retained guard.

`future_available_exact` states, for `suffix ⊆ remaining`, that a normalized
cell is available after the suffix exactly when that source block/resource cell
contains an atom available after selecting `selected ∪ suffix`. This theorem
does not require suffix safety, block ownership, or a clique partition.

`source_transition_exact` identifies guard updates with actual source
reacquisition. Taking a pin requires that the pin is in `remaining`. The skip
equation has no such premise. `safe_union_iff` identifies safe continuation from
a safe prefix with internal suffix safety and avoidance of the acquired blocked
remaining-pin set.

## Compact key and exact source receiver

`compactSourceState` is computable: it retains coverage, blocked remaining pins,
and normalized guard cells only for uncovered blocks. All covered-row cells are
the empty family. Its equality with the generic covered-row mask is proved.

`compact_source_transition_exact` proves exact equality after source skip/take,
including deletion of newly covered cells. `compact_allowed_exact` identifies
the allowed step with source pin safety for a safe prefix and a loopless source.
Equal compact keys have equal allowed choices, equal successor keys, and equal
source satisfiability for every common suffix.

`cellMatching_iff_network` connects guard matching to the previously checked
conditional matching interface. `conditioned_source_exact` and
`compact_successful_iff_source_model` retain all actual hypotheses needed for
the source theorem:

- `suffix ⊆ remaining`;
- `selected ∪ suffix ⊆ deleted`;
- block ownership (`Owners blocks`);
- loopless exclusions (`Loopless edges`);
- a checked exterior clique partition (`OutsidePartition edges deleted label`);
- prefix safety for the `Successful` formulation.

The receiver is the existence of an actual source model with exactly the stated
pin values. `matching_recovers_source_model` recovers that witness.
`compact_certificate_transports_source_model` and
`compact_chain_transports_source_model` instantiate the independently proved
resource-remapping and disjoint-reservation contracts on these actual sources.
The chain endpoint composes checked certificates without assuming primitive
certificate transitivity.

The source acquisition theorem stores at most the length of one block in one
guard cell. Summing all cells yields the explicit conservative bound
`n * sum_i (blocks i).length`. Every retained guard is contained in `remaining`.
These are representation-size statements; they do not bound the number of
retained states or the complete compiler runtime.

## Strict improvement and semantic controls

The four-atom `StrictCompression` example has disjoint positive blocks, a
loopless source, and a checked exterior clique partition. Its old completed
blocker profiles are incomparable in both directions, while its new guard keys
are equal. The partition is checked explicitly; no claim about a particular
greedy acquisition policy is used.

The three-atom `Controls` example has the same source hypotheses and equal
terminal source keys, yet its two fixed-pin source fibers have cardinalities
two and one on the same full variable carrier. A goal requiring one exterior
atom to be true is satisfiable in only the first fiber. Therefore neither raw
model counts nor arbitrary atom-identity goals follow from guard-key equality.

Five independent deliberately false Lean files are rejected semantically:

| Control | False claim rejected |
|---|---|
| `guard_lost_future.lean` | Equal current availability determines future availability |
| `guard_wrong_containment.lean` | Replacing a guard by a superset is safe |
| `guard_omitted_candidate.lean` | One arbitrary representative preserves a complete cell |
| `guard_count_misuse.lean` | Equal terminal guard families preserve raw counts |
| `guard_goal_misuse.lean` | Arbitrary atom-identity goals are preserved |

`verify_guard_controls.py` reruns each control and requires a `decide` rejection
of a false proposition, not merely an arbitrary parser or import error. The
results and complete compiler diagnostics are retained in
`evidence/guard_controls.json` and the five corresponding logs.

## Scope

This is an exact finite existence representation and reconstruction contract.
It is not an exact-counting quotient. An extra goal must be compiled into the
source before acquisition or supplied with a separate preservation proof.
Polynomial per-key storage and lawful local transitions do not establish a
polynomial total number of states, comparisons, certificates, or machine ticks.
No universal P-versus-NP conclusion is asserted by these modules.
