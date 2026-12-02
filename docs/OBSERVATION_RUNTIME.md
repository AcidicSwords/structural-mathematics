# Execute the observation quotient

The repository's observation compiler can now turn its exact finite quotient into an executable transition table. A retained query follows one table edge per action. When the complete quotient would exceed the configured allocation limits, the runtime uses sparse arithmetic directly on the nontrivial Smith coordinates.

The public batch interface opens and checks one immutable source snapshot, prepares its executor, and reuses that model across queries. The historical single-query runner and its proof contract remain available. The new files are an optional execution extension, with a separate statement ledger and verification gate; the preserved source releases and prior evidence are unchanged.

## Run it

Use the pinned Python requirements and Lean toolchain described in [WORKBENCH.md](../WORKBENCH.md). From the repository root:

```sh
python tools/run_observation_batch.py --source examples/compiler/two_mode.json --queries examples/compiler/two_mode_batch.json
```

Each batch entry contains exactly one initial `state` or attained `code`, and a chronological `word` of action indices:

```json
[
  {"state": [1, 0, 0, 0], "word": [1, 0]},
  {"state": [1, 0, 0, 0], "word": [0, 1]},
  {"code": [1, 1], "word": [0, 1, 0]}
]
```

The first two observations are respectively `[5]` and `[1]`. Reversing actions changes the answer; the optimization preserves their order. State entries accept the original canonical prime-integral rational grammar, including `"1/3"` when the prime is two. All runtime arithmetic is exact integer arithmetic modulo the requested prime power.

The report includes input digests, selected backend, carrier size, preparation and kernel-replay times, query time, initial and final compact codes, and protected outputs. `--output` writes the complete report atomically. `--replay-queries` additionally submits each actual initial state, word, output and both compact codes to the historical ground-query checker. This additional check has its own reported cost.

For an application that receives several batches, retain the opened object:

```python
from pathlib import Path
from src.verified_observation_runtime import open_model

source_bytes = Path("examples/compiler/two_mode.json").read_bytes()
model = open_model(source_bytes)

first = model.execute_many([
    {"state": [1, 0, 0, 0], "word": [1, 0]},
    {"state": [1, 0, 0, 0], "word": [0, 1]},
])
second = model.execute_code(first["results"][0]["final_code"], [1, 1, 0])

# Before reusing it for a newly supplied source, require the same snapshot.
model.require_source(source_bytes)
```

The model holds its own source and certificate bytes. A later file edit does not retarget it. `require_source` rejects different bytes; reopening performs fresh acquisition and checking. Returned results, reports and exported tables are detached from internal data. There is no persistent certificate cache or word cache.

### Backends and limits

| Backend | Representation | Per-action work |
|---|---|---|
| `reduced` | Historical reduced vector and matrices | Original integer matrix-vector arithmetic |
| `smith` | Active cyclic Smith coordinates | Sparse modular dot products, with each coordinate's own modulus |
| `table` | Complete attained codes, transitions and outputs | One indexed successor lookup |
| `auto` | Table within both caps, otherwise Smith | The selected backend's work |

The default allocation caps are 65,536 states and 1,000,000 scalar entries. The entry count includes every stored code digit, successor index and output residue. An explicitly requested table that exceeds either limit reports `unresolved`; `auto` selects Smith arithmetic. These are allocation caps, not guarantees that Lean will finish checking a large table within its replay allowance. In particular, the current distinct-code check examines pairs of table rows. Proof resource exhaustion is reported as `unresolved`, never as an accepted table or an impossibility theorem.

The raw constructors in `src/observation_runtime.py` are useful for controlled benchmarking, but they assume an admitted certificate. Applications should call `open_model` to acquire and replay the actual source binding.

## The exact mathematical contract

Let the independently supplied actions be square matrices \(A_a\), and let \(B\) be the protected output matrix. Inputs are rational matrices integral at a specified prime \(p\); the requested modulus is \(m=p^n\). A chronological word \(w\) observes

\[
o_w(x)=x A_w B\pmod m.
\]

The existing compiler checks a detector basis \(P\), reduced actions \(T_a\), and reduced output \(C\) satisfying

\[
A_a P=P T_a,\qquad B=P C.
\]

It also checks a Smith chart \(U P V=D\), with diagonal entries \(p^{e_i}\), and integral inverses for both changes of coordinates. Its existing all-word theorem identifies the entire future observation of a state with its attained compact code. See [the original compiler contract](COMPILER_RELEASE.md), [the certificate checker](../formal/SpectralCertificates/CompilerCertificate.lean), and [compact representatives](../formal/SpectralCertificates/ExecutorCoordinates.lean).

### The executable carrier

The \(i\)-th compact coordinate has exactly

\[
q_i=p^{\max(n-e_i,0)}
\]

possible values. The attained carrier has \(N=\prod_i q_i\) states. Singleton coordinates carry no runtime state and are omitted from the arithmetic loop, while returned codes retain their original full length.

Since \(P V=U^{-1}D\), encoding is directly

\[
\operatorname{code}_i(x)=(xU^{-1})_i\bmod q_i.
\]

This replaces the historical sequence of multiplying by \(P\), rotating by \(V\), then dividing each represented coordinate by its scale. It is valid for the certified integral Smith chart, including coordinates erased at the requested precision; it is not a floating-point rank test.

Write \(s_i=p^{\min(e_i,n)}\). A bounded compact tuple \(d\) has the reduced representative

\[
\gamma(d)=(d_i s_i)_i V^{-1}\pmod m.
\]

The Smith executor acquires the images of the actual cyclic coordinate units under the existing reduced matrices. It checks that a full period of an input digit changes neither any next digit nor the protected output. Linearity then determines transitions on every compact tuple. This retains differing coordinate moduli; replacing the carrier by a vector space would be incorrect in general.

### A finite check proves all words

The table lists every bounded code exactly once. The new Lean predicate checks its cardinality, bounded digits, distinct rows, transition bounds, output bounds, and, for every listed state \(d\) and action \(a\),

\[
\gamma(\delta(d,a))=\gamma(d)T_a,
\qquad
\operatorname{out}(d)=\gamma(d)C.
\]

Induction on the chronological word gives

\[
\operatorname{out}(\delta^*(d,w))
=\gamma(d)T_wC.
\]

The existing accepted source equations identify that value with the original source observation from the canonical representative of \(d\). The new theorem also proves that the final code's representative has the same **entire future observation** as the source successor. A separate cardinality argument proves unique coverage of every valid compact tuple. Combined with the existing compact-representative theorem, this is the full attained quotient, including rank-zero and precision-zero cases.

These are implementation correctness theorems built from the existing compiler mathematics and ordinary finite-state simulation. No new general minimization theorem or matrix-multiplication exponent is claimed.

## What is checked, and where

`tools/replay_observation_table.py` snapshots the independent source, certificate and actual exported table. A generated Lean frontend incorporates the unchanged historical source parser and a table parser. Lean opens the three snapshots itself. The kernel proves the original source-certificate predicate, the finite table predicate, and the applied all-word conclusion. Python does not translate the mathematical source into substitute Lean constants.

The returned SHA-256 values identify those exact snapshots. They are checked against the runtime's own bytes before the opened model is returned. Hash agreement alone is never used as a mathematical premise. The universal proof and each replay are checked for unexpected axioms; the permitted set remains `propext`, `Classical.choice`, and `Quot.sound`.

The universal theorem concerns the mathematical table interpreter. The retained Python interpreter and encoder are implementation code, exercised by exact independent tests. A normal batch therefore reports `evaluated` with a kernel-checked model/table. It does not label each Python-computed ground answer as a new kernel theorem. `--replay-queries` supplies that separate proof when required and binds it to the caller's original compact input and actual query bytes. The historical single-query command keeps its original behavior.

The reference tests compare every one of the 4,096 and 64 original states in the two existing examples, and every one-step successor, against independent full-source arithmetic. Additional checks cover noncommuting long words, rational coefficients, dense changes of coordinates, inactive modes, 80-bit precision with table fallback, empty dimensions and alphabets, invalid inputs, changed sources, mutated certificates, detached results, and resource caps. The kernel suite proves refusals for corrupted transitions, outputs, duplicate codes and invalid successor indices.

## Measurements

The reproducible measurement is [the runtime benchmark](../tests/benchmark_observation_runtime.py). Its retained arithmetic record is [observation_runtime_benchmark.json](../evidence/observation_runtime_benchmark.json); the [transcript for the measured revision](https://github.com/AcidicSwords/structural-mathematics/blob/5b5e9182a2b6f11f77b03e402647d00e5201ec77/verification/observation-runtime/summary.json) records the corresponding model opening and kernel replays. The [current verification](../verification/observation-runtime/summary.json) records subsequent runs. Preparation, proof and retained-query costs must be added for a fresh workload.

The recorded run uses **256 queries per case**, new words up to 1,024 actions, and five timing repetitions. Each case executes about 193,000–201,000 actions per repetition. These are retained-query medians in milliseconds:

| Source | Sparse original source | Historical reduced executor | Compact Smith arithmetic | Quotient table | Full-state table |
|---|---:|---:|---:|---:|---:|
| Existing two-mode | 297.772 | 265.847 | 227.565 | **17.713** | 23.889 |
| Existing rectangular | 187.137 | 263.300 | 222.188 | **17.671** | 20.526 |
| Full-rank control | 253.125 | 375.583 | 288.960 | **18.314** | 20.191 |
| Synthetic dense, 16 coordinates | 2,505.860 | 273.016 | 223.174 | **18.698** | Over the cap |

Thus the existing examples ran about **15 times faster than the historical executor**, and about **12.6–12.8 times faster than the new compact arithmetic baseline**. The synthetic case's 134-fold ratio against full-source arithmetic includes both state reduction and tabulation; its incremental ratio against compact Smith arithmetic is 11.9. This distinction prevents attributing the entire scaling result to the newly added lookup backend.

Opening and kernel-checking the public table model cost **23.775 seconds** for the two-mode source and **18.345 seconds** for the rectangular source on this host. These figures include acquisition, runtime construction and proof startup with installed dependencies and a populated build cache. The respective runtime construction costs were 0.757 ms and 1.228 ms; kernel replay dominated opening. A fresh small batch therefore does not obtain the retained-query speedup as an end-to-end latency improvement. Reusing an opened model is the intended workload.

The two-mode quotient runtime retained an estimated 9,041 bytes of Python objects, versus 1,043,854 for the full-state table baseline. These are object-size estimates with shared objects counted once, not process or peak memory. The full-rank control's quotient runtime used more retained memory than its full-state table, as expected when there is no state-count reduction and additional certificate machinery remains resident.

The comparison includes the unchanged historical integer executor, a sparse original-source executor, the new compact Smith executor, and a full-state lookup table under the same state and entry caps. Each path sees the same new words and exact states. Query validation is timed. There is no cached-word shortcut. The original-source baselines need only return outputs, while compact runtimes also return initial and final codes. Every reported result is compared exactly.

For the existing two-mode example, the original carrier has 4,096 states and the attained table has 16: a 256-fold reduction in state count. For the rectangular example, the counts are 64 and 32. Lookup throughput is comparable when both a full-state table and a quotient table fit. The mathematical gain is making the complete table smaller or feasible; it is not a claim that an indexed lookup becomes intrinsically faster merely because the table is called a quotient.

The benchmark also includes a no-compression full-rank control and an explicitly synthetic dense 16-coordinate source. The latter is constructed with \(CP=I\) and

\[
A_a=P R_a C+J_a(I-PC),
\]

so \(A_aP=P R_a\). The two columns of \(P\) observe the total and alternating aggregate; every physical coordinate contributes to the total. The independently generated dense \(J_a\) govern the remaining source dynamics, and the \(R_a\) do not commute. Its full carrier is \(8^{16}\), while the quotient has 64 states. This is a planted structured scaling case, not a sampled production application. The source bytes and generator seed are retained in the benchmark record.

The completed positive kernel replays in the release gate cover the two existing repository examples. A separate attempt to replay the dense synthetic source did not finish and returned no Lean diagnostic; it produced no accepted or rejected mathematical verdict. Its 134-fold arithmetic measurement therefore remains reference-level evidence, not an additional kernel-certified benchmark instance. [Recorded inconclusive attempt](../verification/observation-runtime/dense-replay-attempt.json)

The benchmark reports medians and every timing sample, exact workload/output digests, code acquisition, runtime and table construction, independent table audits, retained Python object-size estimates, and break-even query counts **excluding kernel opening**. The verification record supplies actual kernel costs for its explicitly listed sources. Installing Lean/Mathlib and downloading their build cache are environment setup, outside per-model opening. Timings are host-specific; exact output equality and carrier counts are the reproducible conclusions.

## Reproduce the checks and measurements

```sh
python tools/check_observation_runtime.py --require-ledger --log-dir check-logs/observation-runtime
python tests/benchmark_observation_runtime.py --queries 256 --max-word 1024 --repetitions 5 --output check-logs/runtime-benchmark.json
```

The runtime gate checks the preserved release and the existing workbench ledger, builds the new module with the pinned dependencies, audits all new theorem types and axioms, replays imported project declarations in a fresh kernel environment, and runs both the implementation suite and actual positive/negative file replays. The [extension ledger](observation_runtime_ledger.json) binds the new proof, executable sources, tests, and declared proof scope. The [dedicated workflow](../.github/workflows/observation-runtime.yml) runs the same gate. A `--no-kernel` development run is explicitly partial.

The original full workbench gate remains independently available. This extension does not overwrite old timings or upgrade unrelated mathematical source records.
