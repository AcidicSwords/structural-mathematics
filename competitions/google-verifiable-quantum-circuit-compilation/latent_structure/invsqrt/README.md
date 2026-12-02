# Contextual observation applied to the actual inverse-square-root circuit

## Result

**No improved circuit was found.** This package adds a concrete, exact obstruction
to one proposed representation change. For the actual current 36-qubit source,
none of its **1,716 active paid instructions** can be replaced in the local free
grammars below, even if arbitrary Boolean functions of every causal measurement
record are supplied as coefficients.

| Source instruction | Local replacement language | Exact countercertificates |
|---|---|---:|
| CCX | X/CX updates to its target, controlled by arbitrary causal record functions; other quantum wires remain fixed | 1,656 |
| CSWAP | The same affine XOR delta added to both swap targets, using only other live wires and record functions | 54 |
| CCZ | Diagonal NEG/Z/CZ combinations, controlled by arbitrary causal record functions | 6 |
| Paid instruction with an identically false classical guard | Already inactive | 48 |

The replay uses **653 distinct legal inputs**, covers all source paid instruction
positions, and rejects eight deliberately corrupted certificates. The largest
individual witness has 300 inputs. CCX witnesses need 4–26 inputs and CSWAP
witnesses 6–18. This is a finite counterexample argument, so the negative result
does not require enumerating all 3,133,452 inputs. A single inconsistent subset
precludes an identity over the full domain.

The decisive receipt is `record_branch.certificate.json`. Its status is
`PASS_EXACT_LOCAL_GRAMMAR_OBSTRUCTIONS`; it explicitly records zero priced-gate
improvement and no new circuit. The source is
`../../structure_transport/reference_inputs/invsqrt.kmb`, SHA-256
`4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09`.
The preserved baseline has 36 qubits, 1,433.75 expected Toffoli-like gates,
4.5 expected T-like gates, and 33 arbitrary rotations, as recorded in the sibling
`structure_transport/phase` package. These are gate counts, not a new official
competition score.

This result is **not** a lower bound for arbitrary Clifford rewrites, fresh
ancillas, a different reversible encoding, changed Boolean features, shared
multi-gate arithmetic, or a phase-only implementation that changes intermediate
bits. In particular, the CSWAP grammar excludes both changing target wires from
its generator set. This restriction makes the proposed direct updates valid;
it is narrower than all possible affine circuits on a reachable subspace.

## The lawful translation

At a particular source instruction, write the live quantum basis bits as
Boolean functions

\[
q_i=q_i(x,r),\qquad 1\le x\le3{,}133{,}452,
\]

where `r` is the prefix of raw HMR outcomes. The frozen interpreter represents
them in the Boolean algebra

\[
 B=\mathbb F_2[x_0,\ldots,x_{21},r_0,\ldots,r_{m-1}]/
 (x_i^2-x_i,\ r_j^2-r_j).
\]

Evaluation only on actual admissible inputs and reachable records further
quotients by the vanishing ideal of that source cut. This is the concrete
meaning of changing the language to match what the receiver can distinguish:
two formulas may differ on arbitrary bit strings but agree on every state
the real prefix can produce.

The coefficient ring consists of available classical record functions. For
the negative result we grant an even larger ring: **every** Boolean function of
all raw outcomes already produced. This makes rejection stronger without
granting an invalid implementation. Each coefficient becomes an ordinary bit
when a record assignment is fixed.

For a CCX with controls `a,b` and target `t`, the proposed identity is

\[
 q_aq_b = c_0(r)+\sum_{j\ne t} c_j(r)q_j
 \quad\text{on the active reachable states.}
\]

If true, X/CX target updates with those causal classical guards reproduce the
same basis-state map without an extra phase. The target is excluded so later
terms still read the same source values. Equality on every legal input and
record would extend linearly to all legal coherent input superpositions, while
the unchanged continuation would preserve the original cleanup and phase.
Any emitted candidate is therefore accepted only by the existing full-domain,
all-record, deterministic-phase certificate, not by the discovery subset.

For CSWAP the desired common delta is `q_c (q_a + q_b)`. For CCZ it is the phase
sign exponent `q_a q_b q_c`, and the free diagonal generators are `1`, all
`q_i`, and all `q_i q_j`. These are three specified languages, not an assumption
that nonlinear quantum compilation reduces to linear algebra in 36 dimensions.

### Exact negative certificate

Fix an active causal record `r*`. Let `g_0=1,g_1,...,g_s` be the allowed free
generator functions and `f` the desired target update or phase exponent. A
finite set of actual inputs `W` is a countercertificate if

\[
 \bigoplus_{x\in W}g_j(x,r^*)=0\quad(0\le j\le s),
 \qquad
 \bigoplus_{x\in W}f(x,r^*)=1.
\]

Summing a purported linear identity over `W` gives `1=0`. Record-dependent
coefficients do not evade the contradiction because they have fixed values at
`r*`. This also shows why a failed search and an exact obstruction are different:
the checker needs no optimizer and no Gaussian elimination.

One small witness occurs at zero-based canonical instruction index 270:
`CCX q23 q32 q14`. With the first nine raw measurement outcomes zero, the legal
inputs are

\[
 262141,\ 262143,\ 1048573,\ 1048575.
\]

Every nontarget live-wire column has even parity over these four inputs, while
`q23*q32` has odd parity. The constant column also has even parity. This is an
actual source obstruction to that affine replacement, not a constructed test
circuit.

## What was implemented and checked

`reachable_gate_rewrite.py` first searched the live affine grammar using exact
record polynomials on 6,303 legal inputs. It found no candidates. Its retained
result is `reachable_rewrite.result.json`.

`record_module_rewrite.py` enlarged the coefficients to current classical bit
functions. This still found no candidates. That dictionary is not automatically
the entire Boolean coefficient algebra; its null result alone would not justify
an exhaustive claim. The trace revealed at most four relevant raw record
variables in the quantum state and guard of any active paid gate.

`record_branch_witnesses.py` then searched fixed record branches and extracted
dual parity witnesses. All 1,716 active paid instructions failed already on
their first active branch examined. These witnesses rule out even arbitrary
record coefficients, so enumeration of every coefficient formula is unnecessary.

`check_record_branch_witnesses.py` independently replays their equations. It
does not call the discovery solver. It checks source and Kickmix binary hashes,
canonical instruction text, causal record bounds, actual input range, all
allowed generator parities, the desired parity, and coverage of every active
paid instruction. It uses the separately frozen record interpreter and binds
that interpreter, helper, and trace source hashes in the receipt.

The eight rejected corruptions change the source hash, Kickmix hash, input
domain, input uniqueness, instruction text, record time, witness parity, or
causal record count. The replay was 1.51 seconds on the recorded environment;
that timing is a checker measurement and says nothing about quantum execution
speed.

From the repo root, with the competition environment:

```bash
/workspace/scratch/281fe25db30b/kaggle-projects/google-circuits/.venv/bin/python \
  competitions/google-verifiable-quantum-circuit-compilation/latent_structure/invsqrt/check_record_branch_witnesses.py
```

To reacquire the certificates, run `record_branch_witnesses.py` with the same
interpreter. Both tools accept `--source` and `--output`; replay additionally
accepts `--witnesses`. The supplied replay intentionally refuses a different
source binary or Kickmix runtime. This run uses Kickmix 1.0.0 and NumPy 2.5.5;
no SciPy, LP solver, SAT solver, or untrusted notebook wrapper is needed. The
existing frozen helper modules are required at their sibling locations.

## Reading the repository as applicable mathematics

`reading_map.json` records the source hashes, read scope, declarations, and
translation obligations. It distinguishes full files from selected sections.
The core Lean modules were read, not rebuilt or modified by this experiment.
The parent's release gate is separate evidence. No Python computation here is
presented as a newly kernel-checked Lean theorem.

### Contextual observation and precision

`Observation.stable_relation_sound` and its canonical factorization
theorems say that a transition-stable, observation-preserving relation protects
every continuation, and that the attained behavior representation is a minimal
sufficient deterministic realization. They do not supply an efficient procedure
to acquire that representation or compile it into cheap reversible gates.

`ObservableSpan.uniform_ideal_transfer` makes an exactly equal detector span
sufficient at every ideal precision. Its finite horizon requires a finite free,
generated module with correct transition intertwining. `DetectorLattice`
constructs this object for the declared linear matrix domain. `HankelRealization`
contains a stronger `global_horizon` over any nontrivial commutative ring,
proved by localization. Thus a Boolean product coefficient ring is not by
itself a barrier. **Freeness, invariance, generation, and actual arithmetic cost
remain substantive obligations.** Thirty-six physical wires do not establish a
36-dimensional closed space of nonlinear Boolean observations.

`PrecisionQuotient` uses the actual attained image `L` and the quotient
`L/(L ∩ precision)`. `PrecisionCardinality` proves the Smith count

\[
 |Q_n|=q^{\sum_i\max(n-s_i,0)}.
\]

The chart witness must prove both image inclusions, including actual preimages;
ambient rank alone is insufficient. `PrecisionCompletion.reconstruct_image`
retains nonsaturated images and commutes with original actions. These are
information and realization results. The number of distinguishable states does
not account for reversible encoding, decoding, arithmetic, or cleanup cost.

The actual runtime implements reduced-coordinate arithmetic, attained Smith
coordinates, and capped complete transition tables. Its table proof checks
every carrier code, transition, and output against an already accepted source
certificate. The runtime tests include the original 4,096-state and 64-state
sources, noncommuting words, odd-denominator rational inputs, 80-bit fallback,
and precision changes that reactivate a previously invisible mode. The
four-coordinate observation demonstration and generated dense rank-two
aggregate fixtures verify these laws; they are not quantum competition results.

`HankelRealization` separately identifies the reachable row-space quotient and
minimal field-linear realization. Its modulus-six example has three additive
observation profiles but only one actual word profile. That is a useful explicit
warning against replacing a real reachable set with its additive hull and then
silently claiming identical state complexity.

### IG: positive structure, entropy, and cancellation

The original IG circuit is a DAG with **strictly positive rational monomial
leaves**, sum gates, and product gates. Both child occurrences are retained even
when they reference the same node. `OccurrenceFlow` proves the exact Newton
projection and the attained entropy identity

\[
 \log_2 Q(x)=\max_{f\in F(Q)}[K(f)+v(f)\cdot\log_2 x],\quad x>0.
\]

Entropy preserves coefficient mass discarded by exponents alone. It is not a
law making probability universally inverse to possibility. A zero reachable
support condition licenses an impossible-branch deletion; a small nonzero
probability only changes expected cost and cannot license deletion under an
exact specification.

`PositiveRate` proves optimal primal/dual certificates, rational occurrence
flows, and actual divergence directions for the positive domain. `FiniteScale`
proves the finite-scale constant and the full coupling statement with the
quantifier order **for every numerator flow, there exists its own denominator
flow**. Checked counterexamples show that one common denominator flow, one
arbitrary pair, or endpoint entropy interpolation is insufficient.

None of these positive theorems can be applied directly to signed phase
amplitudes or XOR cancellation. `SignedCircuit.identityTest_correct` proves
that a general exact signed-order procedure would solve polynomial identity
testing through a shared positive-DAG reduction. The restricted implementation
in `cancellation.lift` lawfully transports same-sign leaf edits through a shared
DAG using the exact product residual identity; arbitrary cancellation is outside
that restricted algorithm.

The IG demonstration genuinely checks shared occurrences, fractional optimal
rates, exact residuals, a degree-2^100 compressed example, certified log
intervals, and aligned circuits with exponential expanded support. These are
tests of declared mathematical inputs and their certificate machinery. Their
compression ratios do not transfer to the inverse circuit until an actual
positive representation, equality bridge, and gate-cost consequence are built.

Two historical prose statuses are stale: `math/OBSERVATION.md` describes parts
of CO.04 as not yet formalized, and the IG.10 source text still describes its
global statement as unformalized. The current Lean declarations and
`docs/CONTRACTS.md` record those principal statements as checked. Conversely,
the current catalog labels IG.05–IG.08 source-only; the positive result must
not be promoted beyond that recorded scope.

## Where this leaves the search

There are now two distinct exact barriers on this actual source: the earlier
33-angle fixed-feature obstruction in `../../gemini_translation/invsqrt`, and
this local live-wire obstruction. Neither forbids a lower-cost algorithm. They
jointly identify what a consequential representation change must alter:

1. Compute different nonlinear features whose weighted phase still satisfies
   the actual inverse-square-root accuracy contract, or synthesize several
   nonlinear gates together with shared intermediates.
2. Permit a different intermediate basis-state encoding only with a complete
   phase and cleanup proof for the unchanged boundary observations.
3. Charge the reversible implementation of the new feature map. A smaller
   abstract quotient or a smaller classical table alone is insufficient.

General partial equivalence and don't-care optimization are established prior
art. Chen, Jiang, and Hsieh's [Partial Equivalence Checking of Quantum Circuits](https://arxiv.org/abs/2208.07564) addresses partially initialized circuits.
Große, Wille, Dueck, and Drechsler's [2008 exact synthesis work](https://doi.org/10.1109/ISMVL.2008.42) already exploits don't-care conditions.
The 2024 ICCAD paper [Quantum State Preparation Circuit Optimization Exploiting
Don't Cares](https://doi.org/10.1145/3676536.3676646) also uses contextual freedom.
This package claims a source-bound experimental obstruction and reusable exact
checker, not invention of contextual quantum rewriting or an optimal compiler.
