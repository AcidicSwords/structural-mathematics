# Verified compiler costs

The benchmark compares exact answers on the same source and precision before
reporting elapsed time. It exercises two public input files, an explicit square
uncertainty source, a source edit, a corrupted certificate, and an exhausted
constructor. The machine-readable record contains the inputs or their digests,
the query seeds, the raw timing samples, and the medians. [Measurement record](../evidence/compiler_benchmark.json) · [Executable benchmark](../tests/benchmark_verified_compiler.py)

## Recorded costs

The run started on December 1, 2026 at 07:38 UTC on Windows 11 with an
AMD Family 25 Model 97 processor and 12 logical CPUs. It used Python 3.12.0,
SymPy 1.14.0 and Lean 4.19.0 in an isolated checkout of the candidate
compiler sources. The host simultaneously ran repository verification.
Each batch below contains 128 requests and exactly 1,964
chronological action applications. Times are elapsed milliseconds. Arithmetic
entries give five-sample medians. Routes that invoke the kernel have one sample.

| Observation workload | Four-coordinate two-mode | Two-coordinate rectangular source |
| --- | ---: | ---: |
| Fresh direct, one request | 0.0167 | 0.0238 |
| Fresh verified, one request with model and ground replays | 45,472.20 | 57,241.78 |
| Fresh direct, all 128 requests | 3.982 | 3.678 |
| Fresh verified, one model replay and all 128 requests | 22,227.93 | 28,222.90 |
| Fresh verified batch cost per request | 173.656 | 220.491 |
| Retained direct, all 128 requests | 3.922 | 3.546 |
| Retained reduced, all 128 requests | 2.929 | 4.672 |

For the four-coordinate source the reduced batch saved 0.993 ms once both models
were already in memory. Opening its checked model took 22,224.74 ms, including
1.86 ms to construct the certificate and 22,221.58 ms for its kernel replay.
For the two-coordinate source the reduced batch took 1.126 ms longer. Opening this
model took 28,217.94 ms, including 3.36 ms for construction and 28,213.30 ms
for replay. Both fresh 128-query workloads cost more through the checked route.

For the complete rectangular probe images, the unrestricted column method
took 26.711 ms and enumeration with the three checked matrix generators
took 25.658 ms across all 64 probes. These arithmetic timings start with the
nominal matrix and generators loaded.

| Square uncertainty over four strengths | Full generic solver | Two generators | Analytic RS.04 |
| --- | ---: | ---: | ---: |
| Solver on prepared matrices, ms | 2.331 | 1.727 | 0.699 |
| Fresh source through all four verdicts, ms | 2.350 | 28,089.38 | 0.794 |

The generic solver gained 0.603 ms across the four prepared cases from using
two generators. The analytic threshold was the fastest route in both rows.
The fresh two-generator route includes 28,087.45 ms to open its checked
model. Timing differences here describe this workstation and these inputs.

The independent-source mismatch refused reuse in 0.0443 ms. Recompilation
and the successful edited ground proof took 55,214.19 ms. Proving the
corrupted basis predicate false through the public verifier took 49,444.66 ms.
The zero-budget constructor returned its unresolved outcome in 0.0197 ms.

## Reproducing the measurement

Run the following from the repository root with the pinned Python dependencies
and Lean toolchain installed. The recorded workload uses 128 queries per
observation source, five repetitions of in-process comparisons, and one
repetition of each operation that invokes the kernel. Add kernel repetitions
to study variation on another machine.

~~~sh
python tests/benchmark_verified_compiler.py --queries 128 --repetitions 5 --kernel-repetitions 1 --output check-logs/compiler_benchmark.json
python tests/verify_compiler_benchmark.py
~~~

A *fresh single query* starts from the independently supplied source bytes.
The verified runner constructs a certificate, snapshots it with the source,
replays the model, executes the requested word, and replays the ground output.
A *fresh batch* constructs and replays one model before it executes the whole
batch through the public reduced arithmetic. A *retained batch* starts with
each model in memory. The batch observes terminal outputs. The compiler also
computes its initial and final Smith coordinates on each call. Installed
dependencies and Lake's existing build cache are available throughout.

The direct path parses the same source and evaluates its original full square
actions in chronological row-vector order, then applies the original output
matrix. It handles rational input by modular inversion. Exact agreement is
checked on every requested output. This path costs the arithmetic and parsing
needed for the answer with no certificate construction or kernel operation.
A reported action step is one application of a source action. All time
measurements use elapsed milliseconds, including subprocess startup when
applicable. The record contains no instruction counts or bit-complexity bounds.

## Matched workloads

The four-coordinate two-mode input has 16 attained classes modulo eight. From
$(1,0,0,0)$, word $[1,0]$ produces $5$. The two-coordinate rectangular example
contains coefficients $2/3$ and $1/3$. From $(1/3,3)$, word $[0,0]$ produces
$7$ modulo eight. Each deterministic batch includes its named example and
words of lengths zero through 32. [Two-mode source](../examples/compiler/two_mode.json) · [Rectangular source](../examples/compiler/shared_probe.json)

Before reporting timings the benchmark also checks every modular source state
and every one-step successor. It verifies that the observed output and each
successor code are well defined on a whole code class. It decodes every
attained code and checks the round trip. The two finite transition tables
have $4096$ source states and $16$ codes, and $64$ source states and $32$
codes, respectively. Each has $32$ quotient edges. This exhaustive fixture
check runs outside the timers. The replayed Lean certificate separately
proves the relationship for all chronological words.

The rectangular uncertainty benchmark observes the whole affine probe image
of a two-by-three matrix modulo eight. For the unrestricted reference it
enumerates attainable columns independently. For the compressed alternative
it sums the images of the three certificate generators with one coefficient
per entire matrix. Both apply the same rational nominal offset. The benchmark
compares the complete images of **all 64** one-row probes element by element.
For a probe $(u,v)$ the column image is the ideal generated by $u$ and $v$
in $\mathbf Z/8$. It has $8/\gcd(8,u,v)$ elements. Three independent columns
give the cube of this cardinality. The respective image sizes $1,8,64,512$
occur for $1,3,12,48$ probes. The executable checks this formula as well.

Reading both rows simultaneously distinguishes the two uncertainty families.
The identity probe takes the nominal matrix plus the top-left elementary
error to $(1,1,0,3,0,0)$ in row-major order. This target belongs to the
full lattice. The compact family has 512 two-row outputs, and enumeration
checks this output is absent. The universal stronger-probe obstruction is
`StressAlphabet.rejects_larger_probe`. [Formal bound and stress transfer](../formal/SpectralCertificates/StressAlphabet.lean)

For RS.04 the source is the nilpotent square action
$T=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$, with prime
two, parent rate one, and independently chosen full entrywise perturbations
$2^M Q$ at each occurrence. All three solvers answer the same unrestricted
valuation-boundedness question and return the sharp intercept when bounded.
The full generic solver uses four elementary directions. The compressed solver
uses two actual generators from the kernel-replayed square certificate. Both
give the parent rate to every augmented letter. The third solver uses the
analytic unrestricted-entry threshold RS.04. Strengths 0 and 1 are unbounded.
Strengths 2 and 3 are bounded with sharp intercept one. The finite-modulus
terminal-output comparison above has its own observation contract. [RS.04 derivation](../math/THEORY.md#rs04--sharp-unrestricted-entrywise-switching-threshold-and-critical-excess)

A one-entry source edit changes the observed output from $4$ to $1$ on state
$(0,1,0,0)$ after word $[0]$. The old certificate is rejected at the source
equality test. The fresh certificate proves the changed output. The second
Smith coordinate grows from two attainable values to eight. The complete
carrier grows from 16 to 64 values. A separate
negative leaves the source untouched, changes a basis entry and reaches a
Lean refusal. A zero-operation construction allowance reports an unresolved
search. These outcomes are recorded separately because they stop at different
stages.

