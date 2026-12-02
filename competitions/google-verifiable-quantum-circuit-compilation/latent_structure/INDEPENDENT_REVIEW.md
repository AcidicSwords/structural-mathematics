# Independent review: contextual DQI phase and chemistry covariance floor

## Status and scope

**Mathematical construction and serialized resource comparison: PASS.** No
incorrect phase, receiver assumption, covariance inequality, or resource-count
comparison was found. This review read the new adapters, their public source
DAG and cleanup helpers, the independent Boolean-polynomial checker, its
execution receipt, the covariance computation, the Lean statements and proof
bodies, and the matching formal receipt. It independently counted operations
and quantum wires in the serialized components and checked receipt/source
hash bindings. It did not rerun a full decoder or official competition verifier.

Two small coverage/documentation issues were reported and resolved during
review: the independent checker now explicitly asserts restoration of the
optional classical zero mask, and both verifiers accept the documented
`--upstream-root` argument. The previously missing reading ledger is now
present. The stronger final independent receipt also covers unclamped
classical coefficient and zero-mask inputs. No unresolved mathematical or
component-contract blocker remains in this review.

## 1. The exceptional-fiber substitution is valid

The upstream `W14_JOINT18` supplies the exact affine relation

\[
Z(D)=[D=0]=g_0+\ell,\qquad \ell=1555
\]

in its documented affine-mask coordinates. The first final product has
coordinate bit 16, and the seventh output is `67091 = 65536 XOR 1555`.
Replacing that product by the affine expression in the six inverse outputs
changes the internal output by `11 * Z(D)` in tower coordinates, or
`53 * Z(D)` in the GF(64) polynomial basis. Here 11 and 53 are bitmask field
elements, not integer scalars in characteristic two.

For the actual quadratic extension, writing `x=a+b*t`,

\[
D=N(x)=a^2+ab+Kb^2,\quad
\overline x=(a+b)+bt,\quad
\operatorname{inv0}(x)=\overline x\operatorname{inv0}(D).
\]

The norm has zero preimage `{0}`. Therefore
`conjugate(x) * 53 * [N(x)=0] = 0` on every input, including zero. Multiplication
by the receiver removes exactly the exceptional output discrepancy. Any
classical or quantum coefficient subsequently observing the inverse12 value
therefore sees the same value and phase.

This is stronger than checking only nonzero inputs and different from claiming
that the scalar inverse6 output itself was preserved. Its zero output really
changes to 53. The zero-fiber argument is necessary.

The optional `[x=0]` phase uses the original seventh expression with a
**classical** coefficient. Its product contributes a classically controlled
Clifford phase, so its evaluation does not reinstate a quantum Toffoli.
Passing a quantum zero coefficient would be a different resource contract.

## 2. Measurement cleanup pays for the changed function

`phase32.contextual_modules` creates a new outputs list while retaining the
public DAG's original raw gates, final gate list, and seventh flag expression.
The parent adapter uses the modified six expressions in both forward output
construction and post-HMR phase repayment. The first final product is omitted
because it no longer has a nonzero output mask.

This is the correct cleanup. If the old six expressions were used after
measuring the new outputs, the branch phase would contain the measurement
mask dotted with the exceptional error vector at zero. The modified cleanup
cancels that debt before the retained raw and inverse3 prefix is erased.
The outer norm and its cleanup depend on the preserved outer input and are
unchanged by this internal output substitution.

The general Lean receiver lemma is appropriately conditional. Its linear
receiver is instantiated at finite-field multiplication, or multiplication
followed by the coefficient's linear parity functional. The complex map
`z -> (-1)^parity(z)` is not itself linear in the internal reciprocal. Equality
of the resulting phases, followed by branchwise quantum linearity, supplies
the coherent circuit conclusion. The existing Lean span lemma states that
last step under equality of actual linear maps, not equality of probabilities.

## 3. Independent checker coverage is sufficient for the snapshots

`independent/check_phase_adapter.py` imports no generator, old phase checker,
Kickmix simulator, NumPy, or upstream field arithmetic. It represents values
as multilinear Boolean polynomials whose coefficients are exact truth tables
on all 4,096 outer inputs. Twelve coefficient variables and fresh HMR variables
are distinct polynomial variables. Multiplication uses union of monomial
supports, correctly enforcing `b*b=b`; equal monomials cancel by XOR.

The interpreter's conditional stores, conditional XORs, swaps, phase gates,
and unconditional HMR transitions implement the needed Boolean semantics.
HMR names reused by the serialized circuit receive new symbolic versions.
Dirty resets are refused. Every quantum input and workspace bit is checked
against its initial value, and the final complete phase polynomial is compared
with the desired inverse phase. The oracle uses polynomial extended Euclid
modulo `0x1053` and checks every nonzero input times its computed inverse.

The quantum artifact consequently covers all `4096 * 4096` input/coefficient
basis states and all `2^21` raw record assignments algebraically. The added
unclamped classical interfaces cover all 4,096 classical masks, and the
optional zero-mask interface additionally covers both values of that bit.
For the latter case, record-variable indices start after all thirteen input
variables, so the zero input and first measurement record cannot alias.
All thirteen exposed classical inputs are explicitly restored. HMR acts on
computational bit functions, so its outcome amplitude has the same magnitude
on each branch; the explicitly checked sign and restored data determine the
branch map. Equality on these basis states extends to coherent superpositions.

The stored receipt reports rejection of deterministic-phase, input, workspace,
coefficient-sensitive-phase, and record-sensitive-phase corruptions. Its
script and circuit bindings were inspected. This review did not repeat the
same exhaustive proof execution unnecessarily.

**Audit assertion gap resolved:** the initial checker omitted the extra `b12`
restoration assertion in `phase32_zero.kmx`. The revised checker now includes
it. In addition, `emit_classical_interface.py` emits the actual adapter with
uninitialized external classical inputs, and the revised interpreter proves
the contract simultaneously for every assignment to those inputs. The final
receipt covers nine artifacts and, for the optional classical interface,
`4096 * 4096 * 2 * 2^21 = 70,368,744,177,664` assignments by exact polynomial
identity rather than enumerating or sampling them. The refreshed script and
all nine circuit digests match that receipt.

## 4. Resource comparisons are genuinely like-for-like

Counts below were independently read from the serialized KMX snapshots.

| Artifact | CCX | CCZ | Toffoli-like | Quantum wires | Private quantum wires | HMR | CX | Total instructions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Public classical phase34 | 34 | 0 | 34 | 33 | 21 | 21 | 1,105 | 1,710 |
| New classical phase32 | 32 | 0 | 32 | 33 | 21 | 21 | 1,202 | 1,797 |
| New classical phase32 plus zero phase | 32 | 0 | 32 | 33 | 21 | 21 | 1,388 | 2,001 |
| Public quantum phase64 | 34 | 30 | 64 | 45 | 21 | 21 | 1,304 | 1,685 |
| New quantum phase62 | 32 | 30 | 62 | 45 | 21 | 21 | 1,401 | 1,772 |

The 34-to-32 decrease is `1/17 = 5.882...%` of the public component's
Toffoli-like count. The 64-to-62 decrease is `1/32 = 3.125%`. Both retain the
same input/output contract, qubit counts, and HMR count. Each adds 97 CX and
87 total instructions. Thus the gain is in the stated expensive-gate metric;
it is not an instruction-count or measured wall-clock improvement.

The two steps also have different provenance: replacing the older 19-AND
scalar DAG by the public 18-AND DAG gives 34-to-33, and the contextual
zero-fiber substitution gives 33-to-32. The same changes give 64-to-63-to-62
for quantum coefficients. The public held-flag 17T routine has a different
interface because it receives an already computed exact zero flag; it is not
a cheaper same-interface baseline for this comparison.

No evidence here establishes a reduction in the current compiled 900-qubit
decoder, a submission score, global circuit optimality, or general publication
novelty. Integration and full-decoder verification remain separate.

## 5. Public attribution must include the zero relation

The public source at commit
`884620713e9a074503f90b4435500b4d941f7817` contains all of the following:

* The 18-AND `W14_JOINT18` DAG and its basis transforms.
* The exact `g0 XOR 1555` zero relation.
* `phase_inverse6_heldflag17`, which uses that relation with a supplied flag.
* The arithmetic, reversible linear transforms, and measurement cleanup
  helpers reused by the adapters.

The new adaptation is the use of the outer norm-zero receiver to omit the
flag-dependent correction in this consumer, together with the corresponding
modified-output cleanup. Credit the published relation as well as the DAG;
do not describe it as a newly discovered inverse identity. The DQI README
retains the public source and the upstream receipt's licensing-lineage caveat.
No blanket authorship or historical licensing conclusion is established here.

## 6. Covariance floor and source arithmetic are sound

For every real rectangular factorization, including a different finite number
of columns,

\[
\sum_c\left(\sum_i|A_{ic}|\right)^2
=\sum_{i,j,c}|A_{ic}A_{jc}|
\ge\sum_{i,j}\left|\sum_c A_{ic}A_{jc}\right|.
\]

This is the finite triangle inequality. Dividing by four gives the two-body
normalization bound used by the source. For each unordered row pair let
`P` and `N` be the positive and negative masses of its columnwise products.
The off-diagonal contribution to `costFour - floorFour` is
`2 * (P+N-|P-N|) = 4*min(P,N)`. Diagonal terms have no cancellation.
That proves the exact cancellation-gap formula in `integer_bound`.

The code rejects non-binary64 coefficients before concatenation and then
converts every finite serialized coefficient to its exact dyadic value.
All dyadic denominators divide their maximum, so its common-scale conversion
is exact. Integer products, absolute values, and sums introduce no rounding.
The independent Fraction check samples actual rows and columns; it is not a
second full-matrix computation, and the code correctly distinguishes that
sample audit from the full exact integer evaluation.

The source-bound receipt reports:

| Quantity | Approximation to the exact rational result |
| --- | ---: |
| Current two-body normalization | 270.0451642107316 |
| Same-covariance global floor | 270.0258831378868 |
| Upper bound on any remaining reduction | 0.019281072844811856 |
| Upper bound relative to the two-body quantity | 0.007139943757617424% |
| Groups attaining the floor exactly | Group 2, zero-based |

The floor need not be attainable for every covariance. The gap is an upper
bound on possible improvement, not an assertion that the exact optimum equals
the floor. Exact attainment does certify global optimality of group 2 among
all finite real factorizations of its fixed covariance.

The scope is the same per-group covariance. Equivalent Hamiltonians obtained
by changing the covariance, orbital representation, or grouping are not ruled
out. The result is not a lower bound on all chemistry compiler scores, and the
one-body normalization and priced gate costs are outside this calculation.

`LatentCompilation.lean` proves the general expansion, floor, attainment
optimality, and improvement cap with the stated finite real hypotheses.
It does not formalize the Python dyadic decoder or assert a numerical source
binding. The separate formal receipt matches the inspected Lean source and
reports fresh replay of 13 declarations with only `propext`,
`Classical.choice`, and `Quot.sound` as allowed axioms. The source arithmetic
receipt separately matches `covariance_floor.py`.

## 7. Reproduction corrections checked

At first review, the DQI README advertised `--upstream-root` on both verifier
commands although `verify_phase33.py` exposed only `--output` and
`verify_phase32.py` had no argument parser. The README also referenced a
`READING_LEDGER.md` not yet present in the first inventory. Both verifiers now
parse the root argument and pass it to `load_upstream`, and the reading ledger
is present. These documentary gaps are resolved. The new unclamped classical
emitter also records its source digest and both snapshot digests.

Only this review file was written during the independent review. No adapter,
snapshot, proof file, checker, receipt, or previous chemistry artifact was
modified by the reviewer.

## 8. Reviewed content bindings

Paths below are relative to this `latent_structure` directory. These identify
the inspected revision; later edits require the corresponding review or replay.

| File | SHA-256 |
| --- | --- |
| `dqi/phase32.py` | `e287fab8934cba462b1051e4fabecf08b091f60c6f0098bb4fbff4f16e1d255b` |
| `dqi/phase33.py` | `b3bceab3c78847d1e4d0dc91dd8f6df869af679a45df00d2b99410569b3ed620` |
| `dqi/emit_classical_interface.py` | `a1cd33a9a16a6f28129db990233e1292e600be078b608e0645636db4287735b8` |
| `dqi/evidence/classical_interfaces.json` | `9ed79d7591acf1582ccfc10482e5fbe6e0ccb34ad52cd8ce95a630d64f968daa` |
| `independent/check_phase_adapter.py` | `2ef08e5c31ac1c97b63a9440c8eefd9ea98fc7c8c3180a096a992fe53b9857d5` |
| `independent/phase_adapter_audit.json` | `aca6209641950fb180b469154c0333416280cf34d2a2051cd4ce14f6ad67dbb8` |
| `LatentCompilation.lean` | `96ed47da15e97602c5fb830233399633b5a575021ae4e4aefadbe42a957d00ef` |
| `formal_evidence/result.json` | `f67e931c4ebd2cc3d5f56d97bf78f623f9297b6513afdd02c262ceae1a2fdf0b` |
| `gauge/covariance_floor.py` | `13aaf1ec391da28c58156eaa66d33c8b9078de53b89b5d6b0ec52c5ead077137` |
| `gauge/covariance_floor.json` | `e53524aff7bfd8953694ac20f42f1dc3852a3abd5541b7fe5f9275fa3c6a61b3` |

All nine serialized circuit hashes were checked against that independent
receipt. Public-source arithmetic/DAG hashes are retained by the generator
receipts and `dqi/upstream_binding.json`.


## 9. Addendum: complete source-built 897-qubit integration

**PASS for the reviewed static integration and the stated sampled checks.**
This addendum inspected `dqi/integrate_897.py`, the source loader and tiny
upstream `phase34` wrapper, the original upstream `build_897.py`, both new
build receipts, and `dqi/check_decoder_integration.py` with its result. No
large binary was rebuilt or resimulated in this review. The binary hashes
below were cross-checked between the build and sampling receipts; the
sampling checker itself streams and verifies each binary hash before loading.

The baseline receipt's SHA-256 is
`b3354f60e459dcebe67910363e96498f8bb0aa7f699bc016ef962015c3732fd6`.
It exactly matches the hash declared by the pinned upstream build script and
its `evals/2026-11-27-exp087-pro-q2-897.json` build and official-verifier
receipt. The historical official pass belongs to that baseline hash. It is
not an official pass for the adapted hash
`67c2b2caffee1fea233c47453c7661fa9d92c03cffd574fbd6e459d4465ca979`.

The integration changes only two process-local references to the older
inverse12 phase entry point, before importing the final decoder. The `phase34`
wrapper resolves the patched global on each call, including calls through
aliases to that wrapper. The source files remain untouched and their pinned
manifest is checked before and after construction. The baseline hook forwards
to the original callable; the adapted hook forwards to the reviewed phase32
adapter. The driver, adapter, manifest, and sampling-checker hashes in the
receipts match the files inspected for this addendum.

Both builds record the same seven call-site groups, totaling **38 classical
phase calls**, of which **36 request the additional classical zero phase**.
There are **zero quantum-coefficient replacements**. The held-flag17 routine
is not a patched target and remains unchanged. Thus this integration uses the
34-to-32 classical saving; it does not claim 62T quantum substitutions or
replace an already specialized 17T kernel.

| Complete source-built decoder | Baseline | Adapted | Difference |
| --- | ---: | ---: | ---: |
| Static Toffoli-like count | 454,477 | 454,401 | **76 fewer = 38 times 2** |
| Quantum wires | 897 | 897 | 0 |
| Classical bits | 103,164 | 103,164 | 0 |
| Instructions | 55,778,145 | 55,787,463 | 9,318 more |

These are construction-time static counts. Conditional decoder execution
makes the competition's empirical mean count a separate quantity. The full
instruction increase also includes the different optional-zero-phase
implementation and need not equal 38 times the no-zero component increase.

The sampled integration checker generates exactly four valid syndromes from
explicit distinct error positions and nonzero GF(4096) magnitudes, with error
weights **0, 1, 2, and 31**. It uses modulus `0x1053`, verifies the primitive
cycle for alpha=2, and constructs all 70 syndrome coordinates using the
recorded `k+1` convention. Its phase oracle is the direct binary pairing of
the chosen sparse error vector with independently sampled classical masks.
For both binaries the expected and observed phases are `[0,0,0,1]`, all 840
syndrome qubits and the 49,140 input-mask bits are restored, and all remaining
quantum workspace is clean.

This is a **four-case sampled full-decoder sanity check**, with one simulator
seed. It does not cover every syndrome, every weight-31 error pattern, invalid
syndromes, the full measurement-branch space, or full-decoder coherent inputs.
Those limitations do not narrow the earlier exhaustive component contract,
but they must not be hidden by calling the entire decoder exhaustively
verified. The receipt correctly says `official_verifier: false` and
`score_estimate: false`. Its single fixed-order load/simulate timings are not
a controlled runtime benchmark and establish no simulator speedup.

The resulting supported claim is therefore a **76-gate static reduction in
this reproducible 897-qubit source build, with exact component equivalence
and four sampled integration cases passing**. No current 900-qubit leaderboard
artifact, official adapted-decoder acceptance, mean-T reduction, or score
improvement has been demonstrated by these receipts.

### Addendum content bindings

| File | SHA-256 |
| --- | --- |
| `dqi/integrate_897.py` | `d8807d94b9afe11e5be66dbd57b8e7b1ed9437e945359a05dd149756cf04a8ef` |
| `dqi/check_decoder_integration.py` | `feb6a479c8c65b3618f776bbe4598c28e8472cc8b7c1e02aa53a770c555c0521` |
| `dqi/evidence/decoder897_baseline.build.json` | `dac4fc9a5b24aa803884e4d58b51273f4d6e18148e0518c72a64b2f51a329356` |
| `dqi/evidence/decoder897_phase32.build.json` | `87ca49efd07375527ae514065ff48acf7e14d537bc4c498023916ab3fd56be55` |
| `dqi/evidence/decoder_integration_check.json` | `3285c3d88b957431767d2659c99eac39d587b7abf48eab6a2295a2f3ce6c035d` |
