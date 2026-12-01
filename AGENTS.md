# Instructions for Codex and mathematical research agents

## Objective

Establish and independently verify the actual mathematical theorems, not merely make a Lean file compile. Work on the active project and keep the original source releases immutable. The project is not an exercise in fitting an intuition to mathematics; use counterexamples, literature and exact hypotheses to choose useful directions.

## Before changing anything

- Run `python tools/verify_release.py` before regenerating evidence. Read `docs/MASTER_INDEX.md`, `math/NOTATION.md`, `math/THEORY.md`, `docs/PROOF_STATUS.md`, `ROADMAP.md`, and `formal/Blueprint.md`.
- Use `python tools/catalog.py show RS.05` (or any ID) to retrieve the exact written proof and dependencies. Retrieve source proof text, not a summary, for each premise. Inspect the implementation and its tests. Preserve historical registries and manifests.
- Check current theorem/literature status. A previously known result may still be useful but is not newly solved. Do not treat a conjecture as open merely because a historical document says so.

## Formalization contract

- Compile the inherited starter in `formal/` using its pinned Lean and mathlib. Correct API/elaboration issues without weakening mathematical meaning. No `sorry`, `admit`, `sorryAx`, custom axiom, unverifiable native oracle, fake proof or silent statement substitution. If a proof fails, construct a breaker, refine the theorem and explicitly record the earlier false statement. An incomplete conjecture belongs in an issue, not in imported proof authority.
- Prove general lemmas first (valuation, finite free lattices, word-span horizon, actual tagged generators), then RS.01–05 and OR.01–03. Do not skip exact scalar tag normalization, zero cases, admissibility, finite rank, ramified extension, and source-bound replay obligations. The priority list in `formal/Blueprint.md` provides explicit theorem statements and dependencies.
- For every theorem keep its ID, exact natural-language/math statement, formal declaration name, hypotheses, dependency edges, proof range, implementation routes, positive examples, breakers, and verification evidence. Build logs and `#print axioms` are required. No compiled status until actual execution. Verify statement fidelity separately from compilation. Standard axioms are allowed only as appropriate; never add custom axioms to make a target pass.
- Use proof-producing discovery: numerical or symbolic discovery may be untrusted; accept only through actual exact conditions. Source edits invalidate dependent evidence unless a theorem establishes transfer. Graph/cache proofs require immutable actual source/port/rate binding; a cache hit is not its own proof.

## Research protocol

1. Define the mathematical carrier, question, protected conclusion, hypotheses and exact counterexamples. Separate classical ingredients from candidate extensions.
2. Search literature for the actual theorem and strong baselines. State what changes, what is new if confirmed, and what remains unresolved.
3. Prove the implication in both directions where claimed, including zero/boundary/degenerate cases. Explore necessary conditions and representation changes. Avoid claiming polynomial bit complexity from arithmetic counts.
4. Develop independent exact reference or oracle, adversarial tests and actual witness acquisition. Test rejected and insufficient certificates. Retain losses. Compare lifecycle costs (acquisition, checking, retained query, source edit, bit growth).
5. Formalize and run proof checks; maintain a theorem ledger. Do not let a collection of local identities be mistaken for the complete universal theorem. Add new contracts rather than overwrite historical claims. Update the active catalog and dependency graph; do not mutate original archive bytes.

## Initial milestone

Make the active Lean workbench compile. Next, prove RR.01/SC.01 finite lattice horizon and RS.01 exact linear uncertainty equivalence. Then the rank-one graph theorem and RS.04–05 (sharp robustness and precision bound). Follow with OR.01–03 (complete geometry). These are the smallest coherent high-value chain. Validate the exported exact certificate checker in Lean against the retained JSON fixtures. Do not attempt unrestricted PIT, Skolem, general PDE or rendering performance claims until the exact bridge is established.

## Publication and engineering boundaries

No release may claim a new independent theorem without a meaningful literature audit. No private or third-party archive publication without permissions review. Do not use the mathematical package as an engineering substitute for the CRC/RGM renderer project. Historical source restoration, actual GPU execution and full application performance are distinct obligations. This is mathematical research, not a completed graphics product.

## FI successor obligations

Also read `math/INTERFACES.md` and the appended FI blueprint. The core new object is an operator module, with an explicit hierarchy of shared probes. Never replace a correlated rank-r uncertainty generator by r independently selectable rank-one errors. Never infer full operator equality from single-probe equivalence. Preserve the distinction between exact marked counts, at-most actual edits, and fixed versus switching perturbations. Reuse the nominal chart only within its checked common image, source and rate scope. The new FI reference does not authorize real/continuum/GPU performance claims. Formalize FI.01, FI.05, and FI.06 as their own universal statements rather than merely their local matrix identities.

## Final round: OC.01–07 and machine verification

Read `math/COMPRESSION.md` and the OC section of `formal/Blueprint.md` before modifying the project. Run `python tools/preflight.py` from the root; add `--lean` when Lean is installed. The final ledger is `docs/formalization_ledger.json`. Preserve the original research and archive bytes. No uncompiled candidate may be labeled proved. Do not confuse full-matrix equivalence with equality of all individual operators, or independent choices with tied nonlinear choices. The intrinsic coefficient residue M/πM in OC.01 is not ambient mod-p reduction. For OC.04–05 enforce full-rank sandwich and actual rank-factorable residue tests. Do not replace exact finite coverage with sampling or a numerical rank heuristic. Minimum inside a source need not be assumed globally minimum; use the maximal hull. The prime-specific optimum and the all-prime lower bound have different quantifiers. Keep analytic RS.04 as the stronger performance baseline for unrestricted entrywise uncertainty.

Initial Lean target: compile and audit starter declarations; prove typed span products and FI.05 duality/congruence; prove OC.02 residue lifting and linearized interpolation; prove OC.01 normalized direction criterion and minimum formula; formalize OC.03 direct closure and independent uncertainty transfer; implement exact replay for the small OC.04–05 certificates. Then return to remaining RR/SC/RS/OR proof obligations per the blueprint. Preserve exact mathematical statement fidelity and dependencies; if a claim is false, record a scoped counterexample and repair, not a silent weakening. OC.06 and the algebraic-geometry side of OC.07 may be deferred pending library support; do not create axioms to close them. Use standard axioms only and log actual `#print axioms` checks. Formalization, reference verification and novelty assessment remain independent.
