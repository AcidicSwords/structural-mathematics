# Lean formalization handoff

**Status: NOT COMPILED.** `lean`, `lake`, and `elan` are unavailable in this environment. This is a pinned Lean/Mathlib starter with written proofs, exact Python replay, and explicit remaining proof obligations. It contains local candidate lemmas with no intentional placeholders; no claim of typechecking or kernel assurance. The first Codex task is to build and fix syntax/API errors without weakening statements. Do not interpret a successful build of Core as proving SC.01–10.

## Reproduce

From `formal/`, with elan installed and network access:

```sh
lake update
lake exe cache get
lake build
```

Pin the resolved mathlib commit in `lake-manifest.json` when acquired. Inspect theorem axioms with `#print axioms ...`. Use normal Mathlib axioms only; no custom `axiom`, `sorry`, `admit`, `unsafe` proof bypasses, or unreviewed imported local certificates. Keep the existing theorem statements and proofs in `../math/THEORY.md` as the semantic authority; any correction must be documented and separately justified.

## Ordered work packages

1. Core: build `SpectralCertificates/Core.lean`. It targets span invariance, induction over actual words, finite-rank growth, active perturbation gap, convexity, threshold conservation, and the algebraic end of the observable lasso proof. These are abstract lemmas, not yet the valued-field bridge.
2. DVR horizon (SC.01): finite free invariant module, intrinsic residue quotient, Nakayama, strict dimension growth and exact equality of scaled spans. Formalize arbitrary seed set separately from unit-row lattice. Implement tagged row generation and prove its span equals all short actual word rows. Prove min-pivot selection, including rank-deficient spans. Avoid finite precision ambient reduction as a substitute for intrinsic reduction.
3. Spectral coefficients (SC.02): characteristic coefficient formula; finite extension or normalized ordered valuation; prove lambda equals min root valuation via elementary symmetric functions. Prove repeated word powers and invariant lattice spectral upper bound. Then the finite-field composition factor lemma or import a precisely matching existing theorem. A complete formalization requires actual short word attainment, not just an eigenvalue inequality.
4. Critical checker (SC.03): the independent checker theorem is a high-priority standalone target. Treat a supplied rational basis with weights and a supplied actual word. Prove its soundness for rational rate vectors without formalizing the discovery algorithms first. Implement a Lean exact rational valuation and matrix checker, cross-replay exported Python certificates. Prove rational recovery and base-B decoding separately; then connect to finite affine max theorem. A verified checker may be useful before proof of polynomial acquisition.
5. Prime charts (SC.04–06): characteristic coefficients via exterior algebra, exact count recursion and trace ideals, actual predecessor descent. Formalize the localization-to-integer step for the denominator envelope. Validate the small-characteristic trace breaker. The external finite-field algorithm complexity theorem remains a separate literature dependency, not a Lean placeholder.
6. Observable results (SC.07–08): reachable/observable rank reduction, sharp scalar intercept, actual prefix/suffix bases, minimal Hankel recurrence and matrix companion identities. Formalize p-adic norm inequalities giving the bounded repetition window. Include the zero series and grammar-lift scope explicitly.
7. Transfer (SC.09): strict valuation change preserves residue on witness letters, invariant coordinate bound on all actions, telescoping words and principal-minor polynomials. Prove finite-range exact region constancy, not a global unrestricted statement.
8. End-to-end audit: theorem-by-theorem table of exact Lean names, source statement, assumptions, proof dependencies, compiled status and code checker relation. Distinguish machine-proved mathematics, checked individual instances, exact arithmetic trusted dependencies, external complexity claims and runtime evidence.

Do not introduce a new conceptual framework just to organize these proofs. Use existing Mathlib algebra, valuation and module infrastructure where possible. When a necessary API or theorem is missing, isolate it, prove it or record the blocked obligation rather than asserting it. The main mathematical research is already organized in SC.01–10; independent review and Lean coverage are separate gates.
