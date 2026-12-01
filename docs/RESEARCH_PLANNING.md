# Checked finite research plans

The planner certifies how cheaply a declared set of acquisition actions can reach a particular capability. On the retained modulo-eight observation source, the shared route costs 5 and the direct route costs 8. Both routes establish equality of every future protected observation for the requested pair. The lower-bound certificate proves 5 is the minimum over **every finite walk in the specified palette**, including repeated actions and zero-cost actions.

## Acquisition model

The state is the set of acquired capabilities. Its initial value is `{seed}`. An action can fire when all of its prerequisites are present. Firing adds its conclusion, preserves the other capabilities, and incurs the declared nonnegative price even when that conclusion is already present. The query names one target. The default palette instantiates the shared-work graph from RC.04.

| Action | Required | Acquired | Default price |
| --- | --- | --- | ---: |
| `direct_a` | `seed` | `a` | 4 |
| `direct_b` | `seed` | `b` | 4 |
| `shared` | `seed` | `h` | 5 |
| `reuse_a` | `h` | `a` | 0 |
| `reuse_b` | `h` | `b` | 0 |
| `finish` | `a,b` | `target` | 0 |

The interpretation uses the independently requested source, the single admitted detector chart and the queried state pair. The seed means that the interpreted codes agree and the seed detector equals the protected observer. Capability `a` also certifies both pullback equations. Capability `b` certifies the chart's generation equations. The shared capability `h` certifies both `a` and `b`. The final action applies the checked CO.03 premise rule to derive all-word observation equality.

Corpus admission supplies mathematical evidence for the acquisition actions. The cost model declares which of those certified results can be acquired immediately, and which steps consume a price. Only `seed` is available initially. The prices are exact inputs to this model. Wall time, future unproved premises, uncertain experiments and the cost of discovering unknown proofs lie outside its scope. Adding a new shortcut or changing a price changes the model against which optimality must be proved.

## Lower bound and refusal

The checker parses an upper-bound trace and checks every action, price, premise, target and total. A minimum certificate also supplies a natural-number label `h(S)` for every one of the 32 capability subsets. The label at the initial state must equal the submitted cost. Every target-containing state must have label zero. Every enabled action of price `p` and conclusion `f` must satisfy

```text
h(S) ≤ p + h(S ∪ {f}).
```

For the bridge to `SpectralCertificates.potential_path`, take vertex potential `z(S) = −h(S)` and assign the rational weight `max(0, h(S) − h(T))` to every ordered pair. On an actual enabled action the displayed condition bounds this weight by that action's own price. Induction over the actual walk bounds the sum of its weights by its total charge. The existing path theorem bounds the difference of endpoint potentials by that sum. At a target the difference equals the initial label. A replayed plan attaining this bound is optimal. The argument also applies when several rules reach the same next state with different prices.

The untrusted constructor reuses the existing Dijkstra implementation. For a proposed total `C`, it computes reverse distances on the strictly growing state edges and clips them at `C`. A dead end can receive label `C`. A rule adding an already known fact needs no constructor expansion because its cost is nonnegative. The checker nevertheless tests its inequality.

An unreachability certificate supplies a fact set containing the initial state, closed under every enabled action, and excluding the target. Induction ensures every walk remains inside this set. This establishes unreachability within the declared palette. An exhausted search budget returns `unresolved` without producing a certificate.

## Running a replay

From the pinned workbench environment:

```sh
python tools/replay_research_plan.py construct --plan observation.plan
python tools/replay_research_plan.py replay --plan observation.plan
python tests/verify_research_plan_certificate.py
```

The defaults read `evidence/corpus/mod8.request` and `evidence/corpus/mod8.rule`. To use a separately exported corpus capability, supply `--source REQUEST --capability CAPABILITY.json` to both commands. `--model PATH` supplies an independent acquisition palette and target. `construct --max-expanded-states N` caps the existing search. A constructor run writes the plan only after kernel replay succeeds.

A model is one ASCII line with no terminator. This example declares the default target and costs.

```text
RC.04/1|target|direct_a:4,direct_b:4,shared:5,reuse_a:0,reuse_b:0,finish:0
```

The fixed vocabulary includes the five targets `seed,a,b,h,target`. The list of offers may contain any subset of the six reviewed actions. An empty palette or trace uses `-`. Each price is a canonical unsigned decimal integer. Duplicate actions in a palette and unsupported actions are rejected. A submitted trace may repeat a priced action.

The proposal has the following eight fields joined by `^`. The independent request, corpus capability and model are reproduced exactly. Lean checks their equality and reruns corpus admission before interpreting the trace.

```text
PLAN/1 ^ request ^ capability ^ model ^ mode ^ paid-trace ^ total ^ evidence
```

The spaces above illustrate field boundaries. The actual format has none. In `feasible` mode the final field is `-`. In `minimum` mode it contains 32 comma-separated labels in ascending subset-mask order. The bit weights are `seed=1, a=2, b=4, h=8, target=16`. In `unreachable` mode the trace and total fields are `-` and the final field is the closed-set mask.

## Formal scope

`replay_walk` and `walk_replay` establish both directions of the correspondence between executable replay and legal priced walks. Together with `walk_preserves`, `walk_lower_bound` and `unreachable_of_closed`, they are universal over capability types with decidable equality, finite input lists of priced rules, initial finite states and arbitrary finite walks. The serializer and `plan_sound` specialize those theorems to the supported concrete CO.03 palette above. Each accepted feasible or minimum result proves the mathematical meaning of its actual parsed target. Each accepted minimum also compares its exact price to every feasible trace on the independently supplied model.

The regression suite proves positive and negative decisions about the submitted bytes in Lean. It covers the cost-8 feasible plan and its rejected minimum claim, an understated step price, target changes, repeated and zero-cost actions, an empty plan, unreachability obstructions, stale source data and a fully rebound incompatible detector chart.
