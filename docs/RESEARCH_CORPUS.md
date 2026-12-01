# Research corpus admission

The compiler admits a two-action linear observation rule over the local ring `ZMod 8`, at the zero ideal. A successful replay establishes a ground observation for the requested pair and an equivalence for **every** pair of states of the parsed source.

## Statement and witnesses

The source supplies two 4 × 4 state matrices $T_a$, an observation row $o$, and the requested states. The witness supplies two 2 × 2 detector matrices $U_a$, a 2 × 4 matrix $J$, and a detector column $e$. States are columns in this wire format. Lean verifies all of the following equations on those inputs.

- $e^t J = o$.
- $U_a^t J = J T_a$ for **each** action.
- $e = (1,0)^t$ and $U_0e = (1,1)^t$. They generate the free detector module of rank two. This is the supported generation certificate.
- $Jx = Jy$ for the two states in the ground request.

The first primitive rule derives agreement on the empty word and both one-letter words from coordinate equality, the observation equation, and the two transition equations. The second applies `ObservableSpan.uniform_future_horizon` at $I=0$ to obtain equality on every chronological word. Both rules have a common interpretation indexed by the actual source, witness, and pair. `ResearchCalculus.semantic_soundness` applies to their derivation after Lean checks all four premises. Conversely, agreement on the empty word and on action zero recovers the two chart entries. Thus all-word agreement is equivalent to $Jx=Jy$ on all state pairs. The argument permits a kernel for $J$.

## Retained mathematical result

For the four-coordinate example from equations CO4.8–CO4.9, the first observable is $x$ and the two parsed chart entries are $(x,4y)$. The equivalence therefore has exactly sixteen classes among the 4,096 states modulo eight. The count follows from eight choices for $x$ and two for $4y$. Other precisions and other charts need their respective certificates.

The zero state and `0100` agree currently, then action zero produces outputs zero and four. The zero state and `0227` agree for every future protected output, whereas reading their second coordinate distinguishes them immediately. The tests also recheck an altered hidden transition from fresh source data and reject a proof issued for the old source.

## Compile and replay

Run in the checked-out repository with the pinned Python and Lean environments.

```sh
python tools/compile_research_corpus.py compile --source evidence/corpus/mod8.request --rule evidence/corpus/mod8.rule --output capability.json
python tools/compile_research_corpus.py replay --source evidence/corpus/mod8.request --capability capability.json
python tests/verify_corpus_admission.py
```

The independent request contains `CO.03/Z8|T0|T1|observer|left|right`. Each matrix is row-major. One ASCII digit from 0 through 7 encodes one entry. The rule contains six semicolon-separated fields: the format `RC.05/1`, the full request, the witness `U0|U1|J|e`, the ordered premise tags, the two primitive rule tags, and the protected conclusion. The positive fixture gives their exact spelling. The grammar accepts a single line without a line terminator. A stronger observer requires its own proof and interface.

The exported file retains the rule bytes, request and rule hashes, reviewed CO.03 source and declaration type, and checker source hashes. Replay recomputes the provenance and quotes both original ASCII strings into a fixed Lean program. Lean parses the strings, compares the embedded request with the independently supplied one, and uses ordinary kernel reduction to check the equations. File digests help identify revisions. The proof of acceptance uses structural equality. The existing general-purpose symbolic planner continues to treat its supplied implications as assumptions.

The live statement types, axiom reports and proof dependencies are recorded in the [proof ledger](workbench_ledger.json). The source statements are in [CO.03 and the worked example](../math/OBSERVATION.md) and [RC.05](../math/RESEARCH_CALCULUS.md).
