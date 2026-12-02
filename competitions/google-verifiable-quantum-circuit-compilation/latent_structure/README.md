# Latent structure in the actual competition circuits

**2 December 2026.** A change of an internal function, justified by its downstream receiver, removes two Toffoli-like gates from a public DQI inverse-phase component. The new components and their complete exact checks are in this package. The same substitution has been built into the older source-available 897-qubit decoder. It has not been incorporated into the current compiled 900-qubit submission or evaluated by Kaggle.

| Actual source contract | Baseline | New result | Evidence and scope |
|---|---:|---:|---|
| DQI inverse phase, classical coefficient | 34 Toffoli-like gates, 33 qubits | **32 gates, 33 qubits** | Complete input and measurement-record identity; 5.882% component reduction |
| DQI inverse phase, quantum coefficient | 64 Toffoli-like gates, 45 qubits | **62 gates, 45 qubits** | Complete input and measurement-record identity; 3.125% component reduction |
| Complete source-available 897Q decoder | 454,477 static Toffoli-like gates | **454,401**, same 897 qubits | 38 replaced call sites; exact component substitution, reproduced source baseline, four sampled integration cases |
| Chemistry two-body normalization at fixed per-group covariance | 270.0451642107316 | **At least 270.0258831378868** | Exact global bound, allowing any finite number of factor columns; one group attains it exactly |
| Current chemistry nonlinear caches | 1,226 ANDs across 15 cache prefixes | **1,226 required for those same interfaces** | Exact finite Boolean-function rank bound; does not establish global loader optimality |
| Current 36Q inverse local free rewrites | 1,716 active paid instructions | **All excluded in the stated local languages** | Independently replayed parity countercertificates; no new inverse circuit |

The DQI components each add **97 CX gates and 87 instructions**. The complete 897Q build adds **9,318 instructions** and reduces its static Toffoli count by approximately **0.01672%**. These are resource changes, not an execution-time or leaderboard claim. Here “Toffoli-like” follows the competition convention; it is not the number of single-qubit T gates.

## The representation that produces the gain

The field inverse is factored through a norm to GF(64). An internal inverse can be changed at norm zero, because that exceptional value is multiplied by the original input and the norm is zero exactly when the original input is zero:

\[
x\,[N(x)=0]=0.
\]

The new internal function is the usual inverse plus the GF(64) element encoded as 53 times `[D=0]`. This saves one AND in an existing 18-AND public DAG. Composing the resulting 17-AND partial inverse with the phase consumer, and repairing the measurement phases for the **changed** output functions, gives the 32/62 components. The older public phase component used a 19-AND scalar stage; the complete reduction is two gates. The existing public DAG, zero relation, field bases, and held-zero-flag construction are credited in [dqi/NOTICE](dqi/NOTICE).

This is optimization of an intermediate function modulo the actual receiver's kernel. It does not assume that an incorrect intermediate is harmless to other consumers. [The detailed derivation](dqi/README.md) includes the field basis, gate counts, zero-mask interface and cleanup obligations. [The theory translation](THEORY_TRANSLATION.md) connects this instance to the repository's observation, operator, precision and positive-circuit mathematics and states the limits of each translation.

## What has actually been checked

The [independent component checker](independent/check_phase_adapter.py) reads the final serialized KMX programs. It imports no generator, upstream arithmetic, other circuit checker, simulator or NumPy. Its own Boolean-polynomial semantics and polynomial-Euclid inverse oracle verify all 4,096 field inputs, all coefficient inputs, and every padded raw measurement record. The quantum-coefficient contract includes all 16,777,216 `(x,L)` pairs and all `2^21` record assignments algebraically. Nine snapshots pass; five deliberately corrupted programs fail. The [receipt](independent/phase_adapter_audit.json) binds the exact bytes.

The generator-side check independently uses exponentiation in the external field and a source-bound record interpreter. The complete 897Q baseline reproduces the upstream binary hash. The adapted build replaces exactly 38 old classical phase calls. Four actual valid syndrome/error workloads of weights 0, 1, 2 and 31 pass in both complete binaries with expected phase, restored inputs and clean workspace. That last check is deliberately reported as sampled integration, not exhaustive full-decoder correctness or official acceptance.

[LatentCompilation.lean](LatentCompilation.lean) proves the general exceptional-fiber receiver identity, coherent span extension, constraint antitonicity and covariance lower-bound statements. Its [executed receipt](formal_evidence/result.json) records **13 declarations freshly replayed in the Lean kernel**, including nine theorems, over pinned Lean 4.19.0 and Mathlib. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. The application [formal contract ledger](formal_contract.json) records exact statements, premises, proof ranges, examples, breakers and evidence. These are elementary general lemmas, not a claim to have formalized the Python compiler or every generated gate.

The [independent review](INDEPENDENT_REVIEW.md) checks the component reasoning, resource comparisons, covariance arithmetic and evidence boundaries. The source archives and preceding package manifests remain unchanged. The root release verifier passes all 166 preserved payloads, and the current proof-index gate agrees with the retained core transcripts. The whole core was not freshly kernel-replayed by this application experiment.

## Reproduce

From the repository root:

```bash
# Standard library only; complete exact component audit.
python competitions/google-verifiable-quantum-circuit-compilation/latent_structure/independent/check_phase_adapter.py

# Requires NumPy; exact arithmetic on the retained actual chemistry source.
python competitions/google-verifiable-quantum-circuit-compilation/latent_structure/gauge/covariance_floor.py

# Requires the pinned formal dependencies installed in formal/.
python competitions/google-verifiable-quantum-circuit-compilation/latent_structure/check_formal.py

# Checks frozen files, evidence links and preserved source-package manifests.
python competitions/google-verifiable-quantum-circuit-compilation/latent_structure/verify_package.py
```

Replaying an experiment rewrites its receipt, including elapsed time. Run the package integrity check first when checking an unchanged checkout; use another output path where the tool offers one when retaining frozen receipts. A maintainer may explicitly refresh the package manifest after reviewing a changed result. Manifest verification checks provenance and internal agreement; it does not replace execution of the mathematical and circuit checkers.

The [DQI guide](dqi/README.md) supplies source-pinned generation and full-decoder build commands. The two large decoder binaries are regenerable, ignored intermediates; their source recipes, hashes and build receipts are committed. [Chemistry](chemistry/README.md) and [inverse-square-root](invsqrt/README.md) give the separate exact audit commands and precise rewrite languages.

## Continue from here

The [shared-agent handoff](HANDOFF.md) supplies integration contracts and source hashes. The competitive target remains a verified improvement of the current submission. The next substantial search should change the nonlinear features or the full observed arithmetic, with all phase and cleanup obligations included. Repeating single-gate deletions, fixed-cache resynthesis, or fixed-covariance normalization searches cannot turn the restricted results above into a large gain.

The reading maps in each subdirectory distinguish fully read sources from selected sections. They cover complementary theorem families, Lean declarations, implementations and demonstrations; they are not a claim that every repository proof was manually re-read line by line or re-proved during this experiment.
