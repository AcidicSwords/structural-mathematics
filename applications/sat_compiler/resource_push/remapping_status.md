# Resource remapping proof status

## Completed construction

`lean/ResourceRemapping.lean` imports the acquired SAT baseline through
`GuardAlgebra`. It is checked by pinned Lean 4.36.0 with warnings treated as
errors. The principal construction is generic in the row and resource types;
finite source instances are special cases. Guard sets use the finite ambient
future-atom type `Fin n`.

`Matching demanded incidence` contains a resource choice for exactly the
demanded-row subtype, an injectivity proof, and an incidence proof for every
choice. `HasMatching` is the existence of this structure. The matching theorem
constructs a new matching; target matching existence is never a premise.

For coverage predicates `C_A`, `C_B`, and the exact future coverage `F_S`:

- `Common C_A C_B b` means `¬C_A b ∧ ¬C_B b` (the rows J).
- `Lost C_A C_B b` means `C_A b ∧ ¬C_B b` (the rows K).
- `Demand C_A F_S b` means `¬C_A b ∧ ¬F_S b`.
- `Useful C_A C_B G_A q` means that some row in J has a nonempty source
  guard family at q. It includes all such resources, not merely the resources
  used by a particular matching.
- `GuardCompatible ... q r` requires guard containment refinement at every
  common row: each source guard g has a target guard h with h contained in g.
- `GuardReserved G_B k r` requires the empty target guard.

An `AllocationCertificate` is one injective allocation from the tagged disjoint
union Q_A + K to target resources, with both kinds of local edge proofs. The
shared injection is essential: two separately injective maps would permit a
resource/remapping reservation collision.

## Theorem inventory

| Declaration | Proved result |
| --- | --- |
| `remapMatching` | Generic incidence-level construction: restrict the old matching to common demanded rows, remap its resources, and add disjoint reservations for remaining lost-coverage rows. |
| `remap_hasMatching` | Existence corollary for that explicit construction. |
| `restrictAllocation` | Restrict either tagged domain using injective subtype embeddings; retained local edge proofs transport the certificate. |
| `guardRemapMatching` | Guard-containment specialization constructing the target matching for an arbitrary exact suffix. |
| `guard_matching_transfer` | The corresponding matching-existence implication. |
| `certificate_simulates` | Exact suffix success transfer, including `H_B ⊆ H_A`, arbitrary shared suffix legality, arbitrary exact suffix coverage, and guard matching. |
| `simulates_refl`, `simulates_trans` | Semantic simulation is reflexive and transitive. |
| `checkedChain_simulates` | Every checked primitive-certificate chain preserves all exact successful suffixes. It assumes no transitivity theorem for primitive certificates. |
| `CheckedChain.append` | Explicit concatenation of checked chains. |
| `transform_certificate` | Preserves a certificate under shared added coverage, monotone blocked-set update, and local guard operators that preserve refinement/empty guards and cannot create a nonempty family from an empty one. |
| `advance_no_birth`, `advance_empty` | Prove the needed local properties for the normalized skip/take operator. |
| `advance_certificate` | Shared skip and take preserve the certificate by restriction; newly covered rows and newly empty useful-resource cells are dropped. |
| `maskCovered_successful_iff` | Emptying the stored tables on covered rows leaves exact suffix success unchanged. |
| `maskCovered_certificate` | A certificate survives the same covered-row masking. |
| `maskCovered_advance` | Masking commutes with skip/take after masking the result. |

`State` stores covered rows, future-blocked atoms, and guard tables. Its
`Successful` predicate has exactly three factors: shared suffix legality,
blocked-set disjointness, and the residual resource matching. The source-level
meaning, prefix safety, incidence acquisition, source transition equalities,
and terminal SAT equivalence are supplied by `GuardSource`; they are not
silently assumed to follow from an arbitrary abstract state.

## Formal examples and rejection controls

`lean/ResourceControls.lean` proves a positive two-row/two-resource example in
which the common row changes resources and the other resource is reserved for
lost prefix coverage. `remap_reservation_positive_all_suffixes` derives success
for every suffix through the general certificate theorem. `positive_skip_and_take`
uses the general update theorem for both decisions.

The same file proves three explicit obstruction theorems:

1. `resource_injectivity_is_necessary`: a map collapsing two resources preserves
   the individual target-incidence tests, while the two target rows cannot be
   matched.
2. `cross_tag_separation_is_necessary`: separately injective maps on two singleton
   tags can reserve the same resource, again preventing a target matching.
3. `reservation_future_immunity_is_necessary`: a singleton guard is available
   at the empty suffix and becomes unavailable when its atom is selected.

These show failures of generally removing the hypotheses. They do not claim
that this sufficient certificate is a necessary condition for every possible
semantic simulation or every restricted legal-suffix domain.

`controls/remap_*.lean` are deliberately false finite propositions. Their
expected failure is a `decide` diagnostic saying the proposition is false, not
a parser failure, missing import, missing instance, or unrelated type error.
The four controls remove resource injectivity, cross-tag separation, future
immunity, or blocked-set inclusion. `controls/run_remap_controls.py` checks
that semantic rejection and writes `evidence/remap_negative_controls.json`.

## Scope and costs

This is a correctness theorem for certificate-checked pruning, not an assertion
that a certificate exists between arbitrary states. It retains every exact
successful suffix and may reject otherwise sound semantic reductions.

The theorem is independent of the matching algorithm used to find the finite
certificate. The proof's choice of a target row's tag uses classical decidability
for arbitrary coverage predicates; finite executable implementations instead
evaluate the finite coverage tables. The executable source replay and matching
checker require their own source-to-table and cost contracts.

No polynomial bound on the number of retained states follows from this proof.
Likewise, the module proves neither a universal SAT runtime bound nor a claim
that the compatibility graph is cheap independently of the number and sizes of
the stored guards. Those dimensions and the actual execution clock must be
charged by the outer cost theorem.

There are no `sorry`, `admit`, `native_decide`, or custom axioms in the positive
modules. Their ordinary foundational axiom audit is part of the assembled
project audit.
