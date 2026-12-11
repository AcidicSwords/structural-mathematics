# Source-acquired parameter elimination

This extension removes certified parameters from the exact representation. It
does not claim that its finite checks succeed far enough on every source to
make arbitrary SAT polynomial. All new files are in this directory; the prior
`matching_extension` checkpoint is unchanged.

## 1. Exchange dominance

For positive blocks `blocks` and negative binary edges `edges`, `Dominates u v`
checks all of the following against the actual source:

1. `u != v` and the edge list is loopless.
2. Every positive block containing `v` also contains `u`.
3. For every `z` outside `{u,v}`, an exclusion `u-z` implies an exclusion `v-z`.

The source checker quantifies over vertices, blocks, and list membership. It
does not quantify over assignments or invoke a SAT solver. Duplicate clauses,
duplicate literals, and repeated edges do not invalidate the semantic theorem.
The Python block reader accepts positive clauses and negative binary clauses;
other clause forms are rejected by that reader.

The executable repair is

\[
w'(v)=0,\qquad w'(u)=w(u)\lor w(v),\qquad w'(z)=w(z)\quad(z\notin\{u,v\}).
\]

`repair_preserves_source` proves that it maps every source model to a source
model. It is idempotent and fixes every source model already having `v=false`.
Consequently the source is satisfiable exactly when its restriction to
`v=false` is satisfiable. The proof requires no block ownership hypothesis.

`source_projection_exact` preserves the full existential relation on all
coordinates outside `{u,v}`. `source_receiver_iff_drop_false` allows every
continuation closed under the repair. The syntactic sufficient receiver check
permits every literal except `+v` and `-u`, and applies to both conjunctive pins
and arbitrary CNF continuations. A protected goal is part of the receiver; it
must not silently disappear.

`symbolic_parameter_drop_false` inserts `v notin selected` into the existing
symbolic matching readout. This corollary retains `Owners blocks` and the actual
`OutsidePartition edges deleted label` certificate. Source dominance does not
imply either matching hypothesis.

## 2. Exact twins and counting

Mutual dominance means identical positive roles and identical external
exclusion neighborhoods. An internal `u-v` edge may still exist. With `t=u OR v`,
`twins_exact_repair` and `pair_state_exact` prove exact source semantics for each
exterior assignment. `twin_fiber_count` proves the raw lift weights:

| Retained OR bit | No internal edge | Internal edge |
|---|---:|---:|
| false | 1 | 1 |
| true | 3 | 2 |

These weights multiply the residual-model indicator. An unsatisfied residual
has zero lifts. Uniform weight one is false even for a single block `{u,v}`:
there are three raw source models and only one model with `v=false`.

The count statement is conditioned on the exterior assignment and is about
the positive-block/exclusion source. It does not identify source-CNF model
counts with translated-target counts, matchings, or selectors. The executable
twin count mode rejects every protected occurrence of either atom; retaining a
goal such as `+u` would require a different joint fiber weight. The existence
mode can still accept that goal because the repair preserves it.

## 3. Composition and the remaining parameter cost

`DominanceSequence.lean` composes actual repairs. Besides checking each source
dominance condition, `CheckedPlan` ensures no keeper is any dropped coordinate.
This prevents a later step from reviving a previously eliminated parameter.
`checked_plan_receiver_exact` supplies an explicit composed witness and retains
every repair-closed receiver.

`checked_plan_symbolic_exact` restricts the selected set to
`deleted \ dropped steps`. Ownership, looplessness, and the outside partition
remain hypotheses. The exact remaining assignment count is

\[
2^{|D\setminus R|}=2^{|D|-|R|}\quad\text{when }R\subseteq D.
\]

It remains exponential in the number of uneliminated parameters. A polynomial
scan or representation bound does not remove this existential readout cost.

## 4. Pure signed occurrences and actual CNF substitution

`PureParameters.lean` scans all actual signed literals. A value is dominant when
every occurrence of that variable has the favored polarity. This includes the
positive-block cases “no exclusion occurrence, choose true” and “no demand
occurrence, choose false.” Arbitrary goals and continuations can be appended
before the same scan.

`PureRestriction.lean` defines a genuine residual CNF: remove clauses satisfied
by the chosen setting and delete the other occurrences of the variable.
`restriction_exact` proves its assignment semantics. `trace_lift_sound` proves
the reverse reconstruction for every substitution trace, and
`lawful_trace_exact` supplies the forward existential direction when each step
has its pure-polarity certificate at the current residual.

The clause count and literal count cannot increase. If `S(F)` is the number of
clauses plus literal occurrences, `trace_scan_polynomial_bound` proves

\[
\sum_{j<k}S(F_j)\le kS(F_0).
\]

The Python pass chooses a currently occurring variable and removes it, so it
has at most the initial number of variables in its trace. Its acquisition uses
at most three full literal scans per successful step and one final failed
polarity scan. Independent certificate verification and final witness checking
are additional passes. Their stated upper bounds are recorded separately in
`parameter_tests.json`; the measured acquisition counters do not pretend to
include those later rechecks. The result is a polynomial preprocessing and
witness-transport budget, with unresolved residual SAT cost left explicit.

## 5. Concrete improvement on the previous parameter trap

The previously tested connected reduced occurrence family is

\[
F_m=\bigwedge_{i=1}^m
[(x_i\lor y)\land(x_i\lor y\lor z_i)\land(\neg x_i\lor y)]
\land(\neg y\lor z),\qquad m\ge1.
\]

It had `7m+2` reduced occurrence atoms, `m+1` disjoint local obstructions, and an
acquired deletion set of size `3(m+1)` in the previous checkpoint's tested
sizes. That earlier observation was a limitation of a specific readout, not a
lower bound on the SAT problem or on all readouts.

The new source pass sets pure-positive `z=true`. Then `y` is pure positive, and
`y=true` satisfies every remaining clause. Exactly two substitutions suffice
for every `m`; the executable family test checks `m=1,2,4,8,16,32,64`.

The target-side test first runs the original constructor and existing private
padding/twin reduction. It then eliminates the reduced occurrence CNF itself.
The positive `z` occurrence is isolated and can be set true. The negative `y`
occurrence loses its positive block and can then be set false. The positive `y`
occurrences become harmless true choices, and the remaining negative-only
occurrences can be cleared. The implemented trace is fully validated and lifted
through the original padded target to a checked original-source witness.

| m | Source literal reads in acquisition | Source steps | Target literal reads in acquisition | Target steps |
|---:|---:|---:|---:|---:|
| 1 | 39 | 2 | 188 | 7 |
| 2 | 74 | 2 | 537 | 12 |
| 4 | 144 | 2 | 1,730 | 22 |
| 8 | 284 | 2 | 6,096 | 42 |
| 16 | 564 | 2 | 22,748 | 82 |
| 32 | 1,124 | 2 | 87,732 | 162 |
| 64 | 2,244 | 2 | 344,420 | 322 |

The table adds polarity and substitution literal reads. Source parsing,
certificate verification, witness replay, and the preexisting translation are
distinct stages. No SAT oracle or parameter branch is used by either new pass.

For `m>=1`, the two clauses `(x_i OR y)` and `(-x_i OR y)` force `y=true`, and the
last clause then forces `z=true`. Every `x_i,z_i` remains free. Thus the original
raw model count is `2^(2m)`. The source pass fixes only `y,z`; all `2m` other
coordinates remain free, even when its empty residual permits a canonical
single witness. Pure elimination generally is not a model-count identity.

## 6. Validation and trust scope

Run:

```text
python hall_push/boundary/verify_dominance.py
python hall_push/boundary/test_parameter_elimination.py
```

`dominance_receipt.json` records the fresh Lean compilation, endpoint names,
source digests, standard-axiom audit, and semantic false controls.
`parameter_tests.json` records exhaustive finite semantic comparisons and the
family measurements. The Python implementation is not claimed to be extracted
or fully verified; it is separately checked against the proved semantics on
the recorded finite families.

The Python suite checks 584 positive-block/exclusion sources and 3,504 ordered
dominance candidates. It accepts 1,380, checks 2,676 source repairs and 1,788
residual lifts, and checks 1,848 exact twin fibers from 462 twin certificates.
It also checks 273 arbitrary small CNFs, 868 pure witness lifts, 17 malformed or
semantic controls, and both elimination routes on seven sizes of the trap.
