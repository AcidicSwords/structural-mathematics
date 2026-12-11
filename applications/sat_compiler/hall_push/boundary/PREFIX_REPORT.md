# Prefix congruence and existence dominance

`PrefixProfile.lean` is frozen and freshly verified. Its separate receipt is
`prefix_receipt.json`: 19 theorem endpoints, four rejected semantic false
propositions, and only the standard `propext`, `Classical.choice`, and
`Quot.sound` axioms. Together with `dominance_receipt.json`, this directory
contributes 82 endpoints and 13 semantic false controls.

## Exact state meaning

For a safe selected prefix `T`, unprocessed pins `U`, and full parameter set
`D`, the state consists of:

| Coordinate | Exact source meaning |
|---|---|
| covered | Positive blocks hit by `T` |
| future | `U ∩ N(T)` |
| outside | `(V \ D) ∩ N(T)`, including atoms without positive-block owners |

The next singleton pin contributes its block membership, its source neighbors
among the remaining pins, and its source neighbors outside `D`. On a false
setting, remove the processed pin from `future`. On a true setting, union those
singleton contributions into the state and then remove the processed pin from
`future`.

`source_transition_exact` proves these updates equal recomputing the entire
profile from the extended source pin set. `allowed_source_exact` proves that a
true transition is permitted exactly when it preserves pin safety, assuming
the source edge list is loopless, the old prefix is safe, and the processed pin
belongs to the remaining set. A false transition is always permitted.

`equal_prefix_key_allowed` and `equal_prefix_key_successors` prove equality
congruence. This is the justification for merging equal partial states and
summing their path multiplicities. Equality of only the terminal coverage and
outside-blocker pair is insufficient during prefix extension.

## Stronger existence simulation

The direction is explicit: `Simulates easier harder` means

\[
C_{harder}\subseteq C_{easier},\qquad
F_{easier}\subseteq F_{harder},\qquad
O_{easier}\subseteq O_{harder}.
\]

`simulates_allowed` proves that every permitted action of `harder` is permitted
for `easier`. `simulates_advance` proves the three inclusions survive either
choice. `simulation_composes` proves this for every finite common future action
sequence.

At the end, `future` is empty and this relation becomes the terminal pin-profile
dominance proved in `CompatibilityPush.PinProfile`. The endpoint
`terminal_simulation_transports_goal` applies its explicit overwrite map to
obtain a source model with the retained pin choice and the same exterior. Every
exterior-invariant goal is preserved.

This justifies discarding a dominated state for existence. It does not preserve
raw model counts or the number of safe pin sets. The weighted automaton and the
existence frontier must remain separate objects. An arbitrary goal involving a
changed pin is not covered by the exterior-invariance hypothesis.

## Independent implementation review

The actual Python readers are root-owned `profile_dp.py` and
`profile_frontier.py`. No changes to those files were made in this review.
`review_profile_certificates.py` independently checks malformed certificates;
its digest-bound results are in `profile_review.json`.

The tested mutations include lost coverage, an extra future blocker, an extra
outside blocker, an omitted candidate-to-survivor certificate, a forged prefix
representative, a deleted terminal frontier, high invalid bits in each of the
three masks, a representative selecting nonexistent pins, incomplete terminal
UNSAT readout, and an incorrect reported SAT witness. All were rejected.

The formal file proves the finite source transition and simulation laws. It
does not claim that the Python mask encoding, dictionary implementation, full
weighted recurrence, or entire certificate reader was extracted from Lean.
Root's exhaustive recurrence tests and this independent mutation review are
separate implementation evidence.

## Cost accounting

Let `k=|D|`, `B` be the number of blocks, and `O=|V\D|`. A weighted state needs
at most `B+3k+O+1` payload bits for its three masks, one representative pin mask,
and a multiplicity no greater than `2^k`. This excludes ordinary indexing and
object overhead. Charge this width against the total number of retained states,
including intermediate layers.

Every state has at most two outgoing transitions. A direct certificate checker
that replays each stored representative uses up to `k` extra transitions per
state. Source-mask acquisition and each fixed-parameter matching evaluation
remain separate stages.

The current existence-frontier acquisition compares candidate states pairwise.
With `M_i` candidate states at layer `i`, its dominance-comparison work is
`O(sum_i M_i^2)`, with each comparison charged for the three mask widths. The
candidate-to-survivor maps are also output and storage. The recurrence checker
can validate those maps with source-generated candidates and one dominance
check per candidate; maximality of the retained frontier is not needed for
soundness.

These bounds are polynomial in the materialized state/candidate trace. They do
not establish a uniform polynomial bound on that trace for arbitrary SAT.
