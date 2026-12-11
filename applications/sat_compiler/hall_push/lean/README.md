# Source-checked symbolic Hall learning

The six Lean modules contain **75 freshly checked theorem endpoints** and
**7 semantic false controls**. `verify_hall.py` rebuilds them with warnings as
errors, audits every named endpoint, and requires each false control to fail
specifically because kernel `decide` proves its proposition false.

## Exact Hall regions

For a fixed interface `q`, parameter set `T`, original-row set `U`, and resource
set `R`, `SymbolicHall.HallRegion` means:

1. Every row in `U` is currently demanded.
2. Every evaluated incidence from `U` goes to `R`.
3. `|R| < |U|`.

`matching_iff_no_hall_region` and `nonmatching_iff_separator` prove that these
regions characterize failure of the conditional matching exactly. The proof
uses the pinned finite Hall theorem on the subtype of currently demanded rows,
then transports its separator back to original source row identifiers.

The learned Boolean boundary for a deficient pair `(U,R)` is:

> Some row in U stops demanding a resource, or some evaluated incidence from U
> escapes R.

`matching_iff_all_cuts` proves exactness of the complete finite boundary family.
There are at most `2^(b+n)` indexed pairs; a single separator stores at most
`b+n` identifiers. These are not polynomial family-size bounds.

## Ordinary clauses from checked blocker sets

For source blocks `B_i`, deletion set `D`, and a certified clique label outside
`D`, let `P_U` be the parameter vertices in the blocks of `U`. A blocker set
`B ⊆ D` is accepted only if every actual source candidate `v` in those blocks
with `v ∉ D` and `label(v) ∉ R` has an adjacent vertex in `B`.

`HallCubes.checkCube` checks that coverage, the blocker-domain condition, and
strict Hall deficiency against the source. The ordinary learned clause is

```
(some p in P_U is selected) OR (some t in B is not selected).
```

The main endpoints are:

- `cube_forces_hall_region`: falsifying this clause forces the whole Hall region.
- `source_model_satisfies_checked_clause`: an accepted certificate is a global
  consequence of the original source, not just a rejection of its discovery
  assignment.
- `nonmatching_has_violated_cube`: every failed conditional matching supplies a
  currently falsified checked clause. Taking `B=T` proves this without a
  hitting-set search premise.
- `rechecked_blockers_give_sound_clause`: any smaller blocker set is lawful if
  its coverage is checked again; minimality is unnecessary.
- `matching_iff_all_source_cubes`: the complete family of source-checked ordinary
  clauses exactly characterizes conditional matching.
- `falsified_clause_width_bound`: a currently falsified clause has disjoint
  positive and negative variables and at most `|D|` literals.
- `pinned_source_iff_all_cube_clauses`: after also retaining internal pin safety,
  the complete cube theory is exactly the pinned source relation.
- `cube_clause_preserves_goal_models`: arbitrary goals remain attached to the
  same original source witness.

The full indexed cube family has at most `2^(b+2n)` members. Its definition is an
exact finite reference family, not a requirement that a lazy implementation
materialize it, and not a polynomial bound on the number of learned clauses.

The source-level theorems retain `Owners`, `Loopless`, a certified
`OutsidePartition`, and `T ⊆ D`. The per-cube checker assumes that the surrounding
source/partition invariants have already been established; it does not itself
reacquire or certify the outside clique partition.

## Learning and global rejection

`HallLearning` checks finite sequences of source certificates and proves that
their clauses preserve all pinned source models and arbitrary goals. Adding a
clause false at a current candidate strictly decreases the semantic candidate
set. That set is bounded by `2^|D|`; no polynomial learning-length theorem is
asserted.

`checked_empty_candidate_set_refutes_source` requires both checked learned
clauses and explicit coverage: no parameter assignment remains that satisfies
internal safety and every learned clause. A single failed parameter or a
partially explored branch is not a global UNSAT certificate. A concrete search
or proof-tree reader must justify that coverage separately.

## Controls and proof boundary

The false controls catch ignored optional demand, unchecked outside candidates,
nonstrict Hall capacity, a reversed blocker-literal polarity, omitted target-pin
safety, ignored unowned outside neighbors, and omitted future-pin blockers. Positive
examples exhibit an actual source model excluded by an invalid uncovered-candidate
clause, and one checked clause rejecting two parameter assignments while keeping
the other two.

## Terminal pin profiles and conditional counts

`PinProfile` stores the blocks already covered by selected pins and every
outside atom adjacent to a selected pin. It includes atoms with no positive
block owner. If the second pin assignment covers at least the same blocks and
forbids no additional outside atoms, `dominant_pins_transport_model` overwrites
only the pinned coordinates and preserves every original model. Target pin
safety is explicit; source safety follows from the original model. No
ownership, looplessness, or outside-clique hypothesis is required here.

The transport preserves arbitrary **exterior-invariant** goals. It does not
claim to preserve a goal that mentions a changed pinned coordinate.
`transportFiber_injective` gives an injection of conditional model fibers and
`dominant_fiber_count_le` gives their exact count inequality. For equal profiles
and safe pin assignments, `equalProfileFiberEquiv` constructs inverse overwrite
maps, and `equal_profile_conditional_counts` proves equality of the finite
conditional counts. Aggregating different pin assignments into one profile
still requires retaining profile multiplicities for a global raw count.

These are profiles after **all** coordinates of D have been assigned. They do
not support arbitrary future pin insertion by themselves. The checked
`terminal_profiles_do_not_record_future_pin_conflicts` example has equal safe
terminal profiles that behave differently when the same additional pin is
selected. A source-derived prefix receiver must also retain which future
parameters are blocked. The separate prefix formalization supplies that law.

All endpoint axioms are among `propext`, `Classical.choice`, and `Quot.sound`.
There are no admissions, added axioms, or `native_decide` proofs. The finite Hall
existence theorem, certificate checking, source implications, and finite progress
are kernel-checked. This layer does not claim an operational polynomial clock
for clause acquisition, a DPLL implementation, or a universal existential readout.

Replay from this directory with `python verify_hall.py`. The runner accepts
`SAT_PREVIOUS_ROOT` and `MATCHING_EXTENSION_ROOT` overrides for pinned local
dependency locations. Its output is `hall_receipt.json`; endpoint inventories
and axiom reports are `HallAxiomAudit.lean` and `HallAxiomAudit.log`.
