# Using the calculus to conduct research

The research calculus expresses which conclusions follow from specified premises. The observation compiler gives a worked example. A parsed modulo-eight rule instantiates CO.03, a macro derives a protected-observation obligation from its declared premises, and a plan attains a matching cost lower bound. [Calculus definitions](../math/RESEARCH_CALCULUS.md) · [Corpus admission](RESEARCH_CORPUS.md) · [Macro derivation](RESEARCH_MACROS.md) · [Plan replay](RESEARCH_PLANNING.md)

## Roles and authority

| Object | Meaning in this project | Required boundary |
|---|---|---|
| Language | Typed propositions, parameters, operators, witnesses and conditional rules | Preserve binding and shared variables; matching prose is insufficient |
| Corpus | Established declarations and their exact source, proof and interpretation records | A fact descriptor identifies a claim; it does not establish it |
| Proof | A derivation that transforms actual premises into the stated consequence | Retain every premise and its scope; no circular rule admission |
| Lean | The formal proof language and kernel checking the supplied formal statements | Statement fidelity and application to source data require their own review/bridge |
| Generator | A bounded search over proposed lemmas, constructions, instantiations and macros | Proposals remain candidates until the required proof and instance checks succeed |
| Conditional boundary | Minimal sufficient premise sets for a fixed target and rule context | Sufficiency does not establish consistency, availability or acquisition cost |
| Planner | A search in an explicit capability/action model | Its optimality is relative to that model and its declared costs |

```mermaid
flowchart TD
  Corpus["Indexed corpus and target"] --> Boundary["Conditional boundaries"]
  Boundary --> Search["Candidate generation and planning"]
  Search --> Check["Proof checks and statement review"]
  Check -->|accepted| Capability["Admitted capability"]
  Capability --> Corpus
  Check -->|remaining gap| Search
  Capability -->|residual update or refinement| Boundary
```

The same rules must govern generated capabilities and supplied ones. A useful new theorem can expand the finite calculus, but it cannot authorize changing the meaning of an old certificate. A conservative macro has a stronger property: it is derived from old rules and preserves their closure for every seed context. It may reduce repeated proof work; semantic conservativity alone does not prove a runtime saving.

## One concrete research loop

1. Retrieve the actual target statement and source bindings with `tools/proof_index.py --show ID`. Identify its carriers, shared witnesses, allowed observations and exact conclusion.
2. List already checked theorem interfaces that could yield that conclusion. Keep each route's necessary conditions explicit. A task dependency is scheduling metadata, not an implication that its conjectured result will follow.
3. For a supported finite vocabulary, compile or inspect the minimal sufficient premise families. This is exact only under the stated rule interpretation. If part of a route has no admission proof, retain it as a candidate and an open bridge.
4. Investigate a missing condition: prove it, construct its witness, refute it with an exact example, or isolate a smaller prerequisite. For unknown outcomes, use a heuristic to choose an investigation; do not present that heuristic as the finite planner's optimality theorem.
5. Check the actual Lean statement and its source instantiation. On success, update the affected boundaries by the residual law under unchanged rules. If a new independent rule is admitted, recompute or prove transfer/refinement of old interfaces.
6. Retain useful derivation fragments as macros with old-rule proofs from their own premises. Measure construction, proof checking and repeated use separately. Return to the next target or prerequisite.

This loop interleaves new conditions and capabilities. It is self-extending through checked additions, with a fixed admission standard. It does not require the generator to prove its own reliability.

## Example: alternative routes to the same future observation

Fix the actual deterministic system `T`, observation `q`, and states `x,y`. The target is `Observation.Equivalent T q x y`.

One existing route is `realization_kernel_sound`: supply an actual exact realization and equality of its encoded states. Another is `plateau_exact`: supply a global consecutive-horizon plateau and prefix agreement for this pair. The detector route can help on linear systems, but it additionally requires its finite generated free module, local-ring hypotheses, equivariant interpretation, and a proved correspondence with this exact protected observation.

To compose two routes, the source, state and protected observation must agree. The CO.03 admission checks the matrices and shared witnesses of the parsed four-coordinate fixture over `ZMod 8`. Its hypotheses determine exactly which observation passes to the conclusion. [Source-bound rule and rejection cases](RESEARCH_CORPUS.md)

The source-level proof can remain inside its module. A consumer needs the precise exported theorem and its justified premises. This is a formal way to transfer a consequence through an interface without duplicating the derivation's internal construction. The existing `derivation_transport` theorem specifies the corresponding rule-preservation condition and only promises a forward implication.

## Reproduce the reference and the checked example

From the verified checkout, use the pinned project environment. [Workbench setup](../WORKBENCH.md#set-up-a-checkout)

```sh
python tests/verify_research_calculus.py
python tests/verify_corpus_admission.py
python tests/verify_research_macros.py
python tests/verify_research_plan_certificate.py
```

The finite symbolic suite tests alternative premise sets and the effect of search caps. In one fixture the minimal missing sets are `{w}` and `{u,v}`. A cap of four subset checks returns `unresolved` and retains the known support `{w}`. [Finite reference results](../evidence/research_calculus_results.json)

In the modulo-eight example the checked planner replays both a cost-5 route and a feasible cost-8 route. A lower-bound certificate proves that 5 is optimal over every finite walk in the declared palette. A different price model needs its own lower bound. [Formal planner and negative cases](RESEARCH_PLANNING.md) · [Released compiler](COMPILER_RELEASE.md)
