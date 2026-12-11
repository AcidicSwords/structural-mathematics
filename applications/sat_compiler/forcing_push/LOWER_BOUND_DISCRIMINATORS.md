> Research-stage review. This records independent inspection of the modular sources. The integrated complete-source replay and current scope are recorded in [the report](../CURRENT_RESEARCH.md) and [the receipt](../evidence/current/consolidation_receipt.json).

# Supplied succinct histories: an exact discriminator

## Result and scope

`SuccinctTraceValidity.lean` adds a concrete, kernel-checked construction. For every binary CNF formula `F`, it produces a self-contained finite binary circuit description `S(F)` with these properties:

1. The decoder recovers the circuit arity, gate budget, and actual Boolean circuit from `S(F)` alone.
2. The circuit describes exponentially many claimed configurations of one fixed Cook machine.
3. The initial configuration and first physical transition are genuine. Every generated row starts in a block of rejecting halted configurations.
4. Every adjacent physical transition in that supplied history is valid if and only if `F` is unsatisfiable.
5. If `F` is satisfiable, there are concrete adjacent supplied configurations `u,v` with `tick u != v`.
6. If `L` is the length of the existing binary CNF encoding, then `|S(F)| <= 12 L^2 + 47 L + 42`.

The machine is a fixed one-tick rejector. Its actual execution is trivial. The construction tests validation of the *supplied* generator. It does not claim that producing some valid succinct history of this machine is difficult: a constant-false generator is proved valid at every arity. A different generator can start correctly and still contain a false transition.

There is no unrestricted lower bound, no resolution of P versus NP, and no claim of a formal polynomial-time many-one reduction here. The code has exact semantics, a complete decoder round-trip, and polynomial description size. A physical polynomial-time transducer construction and a physical checker-time theorem have not been supplied. Those distinctions are material.

## The construction

For an actual source circuit `c : BooleanCircuit n`, define

\[
r_c(b,x)=b\mathbin{\wedge}c(x).
\]

This is an actual circuit, obtained by rewiring the inputs of `c` and adding one AND gate:

\[
\operatorname{size}(r_c)=\operatorname{size}(c)+1.
\]

The upstream enumeration orders assignments with first bit false before assignments with first bit true. Consequently the generated row list has the proved decomposition

\[
\operatorname{rows}(c)
=0^{2^n}\;\Vert\;\operatorname{truthTable}(c),
\qquad
|\operatorname{rows}(c)|=2^{n+1}.
\]

Its first row is always false. Identity transitions preserve a bit, so every transition from the false initial bit is valid exactly when every generated bit is false. The second half of the list contains every value of `c`. Thus

\[
\operatorname{IdleRows}(0,\operatorname{rows}(c))
\iff \neg\exists x,\;c(x)=1.
\]

The proof also locates a failure. Given any accepting source input, `true` occurs in the row list. Splitting at its first occurrence and using the proved false initial row gives

\[
\operatorname{rows}(c)=0^{k+1}\;\Vert\;1\;\Vert\;\text{rest}
\]

for some `k, rest`. The false-to-true boundary is an explicit invalid identity transition. This is stronger information than merely restating the negation of global validity, though it makes no efficient first-boundary-search claim.

## Actual Cook configurations

Let `M` be `Resolution.MachineQuantifiers.constantMachine false`. Let `q` be the actual configuration after its first tick from the empty input. The configuration `q` is halted and rejecting. Freeze its tape, and for each generated Boolean row `b` use the actual configuration

\[
H_b=(\operatorname{halted}(b),q.\operatorname{tape}).
\]

The upstream machine semantics preserve halted configurations. Therefore

\[
M.\operatorname{tick}(H_a)=H_b\iff a=b.
\]

The supplied run begins with `q`, followed by the configurations generated from `rows(c)`. `PhysicalRows` checks the actual `Machine.tick` relation between *every* adjacent pair, including the first tick from `M.start []`. The central endpoint is

```lean
PhysicalRows rejector (rejector.start []) (claimedRun c)
  ↔ ¬ ∃ x, c.eval x = true
```

The direct failure endpoint for a satisfiable source supplies a decomposition of the claimed run around adjacent `H_false, H_true` and proves `rejector.tick H_false != H_true`.

This use of a rejecting rather than accepting machine is intentional. It isolates validation of supplied histories from solving the machine's own language, which is trivial. The invalid history is never silently replaced by a different valid history.

## Source encoding and full decoding

The construction reuses the existing `GlobalPush.QuadraticCircuit.encodedFormulaCircuit F`. If `L := (CNFCode.encode F).length`, the existing theorem gives an actual circuit of arity `L+1`, size at most `2L+1`, and exact satisfiability semantics.

Adding the selector gate gives an actual row circuit of arity `L+2` and size at most `2L+2`. Its gate-budgeted binary circuit body has a proved bound

\[
|\operatorname{sourceCode}(F)|\le12L^2+44L+36.
\]

The estimate is deliberately coarse. It follows from the upstream circuit encoding bound with field width

\[
w=\lfloor\log_2(3L+4)\rfloor+1\le3L+5.
\]

The complete word prefixes the body with self-delimiting unary encodings of the arity and budget. Their combined length is `3L+6`, giving

\[
|\operatorname{framedSourceCode}(F)|\le12L^2+47L+42.
\]

`decodeFramedSourceCode` uses the existing unary parser and the existing circuit decoder. The theorem `decode_framedSourceCode` reconstructs the dependent package containing the arity, gate budget, and exact source circuit. It does not require the source formula or its length as an additional decoder input.

`FramedHistoryValid` is a property of the complete binary word: decoding must succeed and the decoded circuit's entire generated history must satisfy the actual physical transition relation. The final representation theorem is

```lean
FramedHistoryValid (framedSourceCode F) ↔ ¬ CNF.Satisfiable F
```

The polynomial word bound is not a polynomial-time bound on constructing the word, evaluating every row, locating the first false transition, or deciding global validity.

## What this discriminates

Replacing a long tableau by a compact row circuit addresses explicit output length. It does not, by itself, establish cheap verification of all local constraints. The family above already uses a fixed trivial machine, one added gate, and simple equality of adjacent state bits, yet its global validity is precisely source unsatisfiability.

An argument that proposes compressed histories should therefore specify whether it needs:

| Proposed requirement | What the construction establishes |
|---|---|
| Some valid generator for a fixed easy machine | A constant-false generator works; this is easy here. |
| Correct initial row | Every constructed generator has it, including invalid ones. |
| Fast access to one generated row | A small actual circuit represents a row, but this does not check every row. |
| Correctness of the supplied generator at all steps | This contains arbitrary source UNSAT through the exact representation theorem. |
| A short certificate of validity | No universal polynomial bound is proved. |
| A uniform physical polynomial-time construction and validator | Neither follows from the description-size theorem; both require separate proofs. |

There may be a special class of generated histories with additional structure supporting fast validation. Establishing that possibility requires an explicit invariant, an efficient constructor preserving it, exact coverage of every translated SAT instance, and a sound validator with a total physical cost bound. This result does not rule out such a class. It rules out the inference that succinct row access and local transition simplicity alone settle that obligation.

## Audit of the multi-cut alternative

No lawful route from the existing crossing arguments to a bound beyond every polynomial exponent was found.

The simple finite-information calculation explains a specific limitation, not a universal lower-bound-method impossibility theorem. An `N`-bit input family has at most `2^N` distinct members. A per-cut injection into transcripts can demand at most `N` bits of input distinction. Summing such an argument over `O(N)` input-spatial cuts yields a quadratic information budget. More cuts beyond the initial input region require an independent theorem forcing the computation to visit those regions; the input-family cardinality argument does not provide it.

Correlated cuts add a second obligation. Statements of the form `for every cut there exists a hard input` do not imply `there exists an input hard at every cut`. For a two-input example, costs `(1,0)` on one input and `(0,1)` on the other give a maximum of `1` at each cut but total cost only `1` on either input. A simultaneous lower bound needs a single witness, a common distribution with a proved expected sum, or another correlation argument. Even when that obligation is met, the elementary input-information budget remains limited. None of this proves that unrestricted computations are fast; it identifies what the counting premises alone fail to force.

Likewise, a fixed polynomial exponent lower bound cannot discharge the unrestricted negative quantifiers. A P-versus-NP separation must exclude every deterministic polynomial-time SAT decider, with every candidate constant and every exponent. The supplied-history theorem concerns representation and validation and does not quantify over all SAT-deciding machines.

## Verification receipt

The module compiles with Lean 4.36.0 and `-DwarningAsError=true` against the current audited `SATFormal` baseline. Its 25 named theorem endpoints were checked with `#print axioms`; only `propext`, `Classical.choice`, and `Quot.sound` occur. There are no added assumptions asserting UNSAT hardness or P versus NP.

The expected-failure control uses the concrete source circuit constantly equal to true at arity zero. Its generated rows are `[false, true]`. After reducing the definitions, Lean rejects a purported proof of validity because

```lean
false = false ∧ false = true ∧ True
```

is false. The failure is semantic, not a missing instance or unavailable theorem.

Artifacts include the module, axiom and statement audit, positive theorem log, expected-failure source and log, and a hash receipt. The existing app source was not edited by this subtask.

## Literature context

This is a concrete integration of the classical succinct-representation phenomenon, not a claim to a new complexity-theoretic barrier. Galperin and Wigderson studied graph properties when a graph has a representation of size polylogarithmic in its vertex count and proved hardness for a broad family of succinct graph properties. Papadimitriou and Yannakakis later established nondeterministic exponential-time completeness for standard NP-complete graph properties under that succinct representation. Those results motivate careful separation of representation size from decision cost; the Lean construction above is proved independently for the repository's actual circuits, binary codes, and Cook configurations.

Primary publication records and abstracts:

- Galperin and Wigderson, *Succinct Representations of Graphs*, Information and Control 56(3), 183–198, DOI 10.1016/S0019-9958(83)80004-7: <https://cris.huji.ac.il/en/publications/succinct-representations-of-graphs/> and author-hosted abstract <https://www.math.ias.edu/~avi/PUBLICATIONS/ABSTRACT/gw84.pdf>.
- Papadimitriou and Yannakakis, *A Note on Succinct Representations of Graphs*, Information and Control 71(3), 181–185, DOI 10.1016/S0019-9958(86)80009-2: <https://www.sciencedirect.com/science/article/pii/S0019995886800092>.

The decisive mathematical statements in this report are supported by the local Lean artifact and its audit. The literature provides context, not an imported proof of the new local endpoints.
