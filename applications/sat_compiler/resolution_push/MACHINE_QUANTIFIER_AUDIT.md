> Audit-stage note. This review records an independent inspection before the final integration. The subsequent complete-source build and axiom audit passed; see [the current receipt](../evidence/current/consolidation_receipt.json) and [the current report](../CURRENT_RESEARCH.md). Two documentation precision points from the fidelity review are incorporated in that report.

# Audit of the full machine target

## Verdict

The existing binary bridge faithfully states the unrestricted deterministic
machine question. It does not silently substitute a restricted SAT family,
a matching algorithm, a finite collection of inputs, or a machine chosen
separately for each input. Its equality theorem is a proved equivalence, not
a proof of its right-hand side. The current acquisition budget theorem has
the same status: it exactly characterizes the outstanding construction and
global cost bound.

The pinned dependency defines `P` and `NP` over `Bool`. This is a legitimate
two-symbol alphabet for the standard P-versus-NP question. It defines
`POver α` for arbitrary input types but does not define general `NPOver α`
or prove invariance under coding every finite alphabet into binary. Thus a
claim that the arbitrary-alphabet transfer itself has been verified in Lean
would currently exceed the checked source. This is a formal scope boundary,
not evidence that the binary machine question is easier or restricted.

No proof of either P = NP or P ≠ NP was found or produced by this audit.

## Audited source identity

- Local application source:
  `structural-mathematics/applications/sat_compiler/formal/SATFormal.lean`.
- Its SHA-256 at the start of this continuation:
  `9a01af4d84b5d098f1b45bea3e2416086088dd99c963c0b015537d4f7d165834`.
- Upstream: `dean-jordan/p-vs-np`, commit
  `49e7ba37f3762d835585a0624c788021cf3d3259`, restored exactly in
  `resolution_work/upstream` for source inspection.
- Budget source: `resource_work/lean/AcquisitionBudget.lean`, SHA-256
  `c69c97168c2b6e4e60df0a81abc79dc2e395d1869108af79a15aa40a6f728482`.
- Compiler version pinned by upstream: Lean 4.36.0.

## Matching the problem definition

| Requirement | Exact representation | Audit result |
| --- | --- | --- |
| Deterministic Turing machine | `PvsNP.Machine α` in `PvsNP/TuringMachine/Core.lean` | Finite states, finite tape symbols, one transition function, one two-way infinite tape with finite nonblank support. Every tick writes one symbol and moves left or right. |
| Physical runtime | `Machine.run`, `Machine.HaltsWithin` | Runtime counts actual machine transitions; halted configurations are held fixed for later clocks. |
| Polynomial worst-case time | `Machine.PolyTime` | `∃ k, ∀ x, HaltsWithin x (x.length ^ k + k)`. One exponent precedes all words and lengths. |
| Ordinary polynomial clocks | `Machine.polyTime_iff_polynomiallyBounded` | Proves equivalence with an arbitrary polynomially bounded time function. The `n^k+k` normalization is not an extra restriction. |
| Cook's machine convention | `Machine.appendixRun_toConfig`, `mem_POver_iff_appendix` | Proves agreement with the appendix configuration rules. |
| Checking relations | `CheckingAlphabet.checkingLanguage R` and `NP` in `PvsNP/Complexity/Classes.lean` | A deterministic machine decides the entire language of encoded pairs `x#y`, not just promised valid pairs. |
| Certificate alphabet | `CheckingAlphabet` in `PvsNP/Complexity/PairEncoding.lean` | Finite and nonempty; may vary with the checker. Pair encodings are injective. |
| Exact witness bound | Definition of `NP` | Exactly `y.length ≤ x.length ^ k`. No hidden additive slack or average-case interpretation. |
| Source language | `CNFSAT` in `PvsNP/SAT/BinaryLanguage.lean` | All binary words are in scope; malformed words are outside the language. |
| NP completeness | `SATAssignment.npComplete_CNFSAT` | Uses a proved finite tableau-generator program, proved register-to-tape simulation, and proved SAT verifier. |
| No unproved compiler premise | `SATAssignment.p_eq_np_iff_CNFSAT_mem_P_verified` | Unlike intermediate lemmas parameterized by `hCompile`, this final endpoint has no residual compiler or checker hypothesis. |

The finite-type presentation is not an infinite oracle. The transition
table is fixed and its domain is finite. Choices of state and tape-symbol
enumerations are fixed per machine. In the Cook–Levin reduction, the
verifier, witness exponent, and verifier-clock exponent are all fixed per
language before the instance varies. That is the required quantifier order.

## Exact outstanding endpoint

Let

\[
  \operatorname{ans}(w)
  = \bigl(\operatorname{solveWord}(w)\bigr).\operatorname{isSome}.
\]

The existing theorem `Joint.Exec.BinaryBridge.equality_iff_clock` proves

\[
\mathrm P=\mathrm{NP}
\iff
\exists M\;\exists k\;\forall w\in\{0,1\}^{*},\quad
\operatorname{state}\bigl(M^{|w|^{k}+k}(\operatorname{start}_{M}(w))\bigr)
=\operatorname{halt}(\operatorname{ans}(w)).
\]

`solveWord` supplies the mathematical specification of the correct Boolean
answer. It is not available as a free operation in `M.transition`. A
construction must provide the finite transition table of `M` and prove the
displayed equation for every input.

The existing theorem `separation_iff_disagreement` gives the exact dual:

\[
\mathrm P\ne\mathrm{NP}
\iff
\forall M\;\forall k\;\exists w,\quad
\operatorname{state}\bigl(M^{|w|^{k}+k}(\operatorname{start}_{M}(w))\bigr)
\ne\operatorname{halt}(\operatorname{ans}(w)).
\]

A disagreement may be a wrong answer or a computation still running at the
clock. It need not be an unsatisfiable example or a failure of a particular
representation.

The bridge is existential: `solveWord.isSome` records whether a satisfying
assignment exists. It does not count assignments, selector choices, matching
witnesses, or auxiliary extensions. A representation with multiple witnesses
per assignment can preserve this decision result while changing counts. Any
counting theorem therefore requires its own fiber or multiplicity statement;
it is neither supplied nor assumed by the class-equivalence theorem.

The application already proves a stronger and useful reformulation in
`Joint.Exec.BinaryBridge.LongValid.separation_iff_long_valid_failure`: for
every `M`, `k`, and cutoff `B`, a failure occurs on a valid encoded CNF of
length greater than `B`. It also has
`separation_iff_total_solver_timeouts`, which restricts to correct total SAT
deciders and requires arbitrarily long valid inputs still running at every
polynomial clock. These are conditional equivalences, not established
lower bounds.

## What the source-trace budget does and does not supply

`ResourcePush.Budget.SourceTrace M word` requires that the first
configuration is exactly `M.start word`, each segment is exactly a run of
the same `M`, and the terminal state is the correct answer. Every segment
cost is counted in the total.

Its local amortized inequality is

\[
c_i+\Phi_{i+1}\le\Phi_i+\gamma_i,
\]

which is proved to imply

\[
\sum_i c_i\le\Phi_0+\sum_i\gamma_i.
\]

The polynomial theorem requires a polynomial bound for both the initial
potential and the **total** credits. A constant cost per stage does not
bound the number of stages; the source already proves an exponential
counterexample to that weakening. An externally selected short certificate
does not replace the actual-run premises. In particular, the source proves
that a correct source trace cannot have zero physical work.

Proofs that trace families exist may use classical choice without making
the solver nonuniform: the same actual machine `M` remains outside the
universal input quantifier, and the segment equations certify its execution.
What is missing is an actual machine with such a globally polynomial trace
family for every binary input. No acquisition strategy in the reviewed
source discharges this universal premise.

## Encoding costs and malformed input

The binary CNF grammar uses unary encodings of natural variable indices.
That does not invalidate NP completeness: the verified tableau generator
uses polynomially bounded dense indices and proves both polynomial output
length and polynomial machine time. It does mean that a runtime statement
about Python objects containing arbitrary binary-encoded integer labels is
not automatically a runtime statement about this exact binary grammar.
An implementation realization must account for parsing, normalization,
word lengths, bit operations, and output costs explicitly.

`BinaryBridge.solveWord` rejects malformed words, and the clock theorem
quantifies over those words too. A candidate algorithm correct only on
valid CNFs still needs a total parser/rejection phase or a proved composition
theorem. Existing range-clock composition theorems can be used when their
actual polynomial transducer hypotheses are supplied.

## Alphabet transfer still outside the checked claim

The upstream `PairedInput` file proves a real physical simulation for an
alphabet embedding into `Bool × Bool`, with at most twice the simulated
steps. This is enough for the three-symbol binary checking alphabet. It is
not a general finite-alphabet coding theorem.

To claim the full arbitrary-alphabet presentation inside Lean, one should
add a general checker-alphabet definition and prove fixed-length block
encoders, decoders, malformed-code rejection, and finite-machine simulation
in both directions, with polynomial overhead. The witness-length
translation must also preserve the exact `|x|^k` convention, including
inputs of lengths zero and one. A theorem merely assuming these simulation
properties would expose the remaining obligation but would not discharge
it.

## New audit module and verification state

`resolution_work/lean/MachineQuantifiers.lean` exposes the same binary
question directly in the user's relation language. It provides a generic
`POver α` exact-clock equivalence, then equality/separation statements for
every finite checking alphabet and relation with the exact witness bound.
It also defines actual one-tick constant-answer machines and proves that
the weakened pointwise quantifier order `∀ word, ∃ M, ∃ k` is satisfiable
for every Boolean specification. This makes the uniformity requirement
reviewable at the machine level.

The new module was compiled successfully with Lean 4.36.0 after the pinned
upstream dependencies were rebuilt. `MachineQuantifierAudit.lean` also ran
successfully: all 13 audited endpoints (five existing bridge endpoints and
eight new audit endpoints) use only `propext`, `Classical.choice`, and
`Quot.sound`. Its printed signatures retain the fixed solver before all
inputs and the exact certificate bound. The output is saved in
`resolution_work/lean/MachineQuantifierAudit.log`.

That new compile imports the preserved `resource_work/audit/SATFormal.olean`
whose source matches the stated baseline hash. It is not by itself a fresh
recompilation of the 40,000-line baseline. A separate consolidated baseline
rebuild is being performed by the parent task. The application tree has not
been edited by this audit.

The current repository's existing audit log records the binary completeness,
clock, and budget endpoints with only `propext`, `Classical.choice`, and
`Quot.sound`. A fresh source scan of pinned `PvsNP/**/*.lean` found no
declared custom axiom, `sorry`, `admit`, `native_decide`, unsafe proof hook,
or externally implemented proof. This scan is supplementary evidence;
it does not replace rebuilding and checking transitive axiom dependencies.

## Remaining mathematical obligations

For equality: construct one finite deterministic machine and prove its
correctness and polynomial worst-case physical clock on every word.
Representation size, certificate size, checking cost, and per-stage cost
alone do not establish that total clock.

For separation: establish the quantified obstruction for every finite
deterministic machine and every polynomial exponent. A lower bound for one
matching representation, one variable order, one boundary elimination
scheme, or one compiler strategy does not quantify over all such machines.

These obligations are exactly the unresolved mathematical content. The
existing Lean equivalences do not remove them, but they prevent replacing
them with a weaker target unnoticed.
