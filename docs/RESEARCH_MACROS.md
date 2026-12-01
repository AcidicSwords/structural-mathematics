# Checked conditional macros

The retained CO.03 macro derives equality of every future protected observation from four facts about one parsed request and witness. Its first primitive step establishes agreement through the short horizon from coordinate equality, the protected row, and pullback. Its second step uses the protected row, pullback, generation and short agreement to apply the uniform horizon. The constructor found the ordered primitive indices `0,1`.

## Proof and replay

`ResearchMacroReplay.replay_derives` proves that every fact reached by a successful ordered trace is derivable from the starting facts using the supplied old palette. A step looks up an original rule, checks every premise and requires a fresh conclusion. A reference to an added macro is outside this palette. Self-dependent steps cannot manufacture their own premises.

The wire is six ASCII fields joined by `~`. They are the version `macro-v1`, verbatim source request, verbatim capability, comma-separated input indices, conclusion index and comma-separated ordered old-rule indices. The delimiter is reserved. Natural numbers use canonical decimal. Empty input and trace lists use an empty field. The consumer supplies its expected source, capability and requested rule independently. Fact positions for CO.03 are coordinates, protected row, pullback, generation, short agreement and future agreement, in that order. The source and capability retain the source matrices, observer, states, and same detector witness.

`checked_derivation` turns acceptance of the serialized candidate into a derivation from its own declared inputs. `checked_conservative` consequently proves that adjoining this rule preserves derivability for every outer seed set and goal. `observation_application` takes the checked ground premises from `CorpusReplay.accepted_data` and interprets the submitted macro derivation through the CO.03 primitive soundness proof. `retained_observation` evaluates these steps on the three checked-in input files. The Python search produces candidates. Importing the project module and reducing the accepted bytes in Lean supplies the proof.

For a fixed old palette, `checked_residual` proves that subtracting newly established conditions from the macro-extended support family answers precisely the original derivability query from those conditions and the remaining assumptions. The Python support interface removes redundant supersets and recomputes through the reference calculus when rules, seeds or sources change. Its supplied conditions remain hypothetical until justified. Tests include a new independent rule that makes the earlier support strictly nonminimal.

## Reproduction

Run at repository root after installing the pinned prerequisites and creating the output directory `check-logs`.

```sh
python tools/compile_research_corpus.py compile --source evidence/corpus/mod8.request --rule evidence/corpus/mod8.rule --output check-logs/mod8.capability.json
python -m src.research_macro generate --source evidence/corpus/mod8.request --capability check-logs/mod8.capability.json --macro check-logs/observation.macro
python -m src.research_macro replay --source evidence/corpus/mod8.request --capability check-logs/mod8.capability.json --macro evidence/research_macro.co03
python tests/verify_research_macros.py
python tests/verify_research_macros.py --measure
```

The generator searches increasing numbers of primitive applications, expands each accumulated fact set once and reports both its depth limit and expanded-state limit. A cutoff returns `unresolved`. Exhaustion describes only the specified finite candidate grammar. The retained source/capability packet and the generated trace can be replayed on a clean build. Altering a source, witness binding, goal or hypothesis requires another valid proof.

## Measured scope

The 249-byte macro required two expanded fact sets and four old-rule inspections to construct. The accepted trace checks two old-rule applications, containing seven premise memberships in total. The measured fixture in `evidence/research_macro_results.json` includes a single construction timing and a separate end-to-end Lean replay timing with modules already built.

For repeated conditional queries, the benchmark visits all 16 subsets of the four allowed hypotheses at this fixed source. Exactly one subset proves the future goal. Saturating the two original rules took 36 premise-set tests across the workload. Reusing the checked macro took 16. This comparison assumes only those four optional input facts and the future-equality query. An independently available short-agreement fact changes that query model.

Searching the enlarged rule list reduced the emitted path from two steps to one but increased rule inspections from four to six. Charging zero for the macro can also change the optimum from two to zero when each primitive costs one. The conservative-extension theorem concerns logical derivability. These exact counters and losses make no general runtime or optimal-cost assertion.

The retained tests cover omitted premises, ambient seeds, a circular ordering, an out-of-range self-reference, repeated inert applications, malformed numerals, duplicate inputs, source/capability changes and a changed goal. Reissuing a syntactically valid macro for a state pair with unequal protected behavior still fails the independent corpus premise check.
