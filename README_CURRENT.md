# Current SAT research continuation

The current source-acquired SAT compiler is maintained in
[applications/sat_compiler](applications/sat_compiler/README.md), continuing
the SI.27 work on this research branch.

Start with [the current mathematical report](applications/sat_compiler/CURRENT_RESEARCH.md).
It develops source-checked Hall learning, exact parameter elimination, weighted
profiles and an existence-preserving simulation closed under future choices.
It retains both successful polynomial families and the counterexample to a
universal bound for the raw frontier.

The complete Lean 4.36 proof source, endpoint/axiom audit, executable compiler,
independent readers, semantic false controls and portable replay are included.
The [SAT contract index](docs/SAT_COMPILER.md) separates the formal statements,
implementation checks and remaining universal cost obligation. The original
release documents and their pinned Lean project remain historical entry points.
