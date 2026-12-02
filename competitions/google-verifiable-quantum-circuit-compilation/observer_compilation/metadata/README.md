# Exact streaming reaction-depth metadata

## Result and scope

The freshly rebuilt seven-anchor DQI candidate has **reaction depth 40,915**
under the official Kickmix recurrence. The fresh scan processed all
**147,255,924 operations**, used **7,040 KiB peak RSS**, and took **30.8299 seconds**
while the separate full host verification was also running.

This is a metadata implementation repair. It does not improve the quantum
circuit, change its price, or establish a new reaction-depth definition.
The original runtime materializes every wide operation object before running
a recurrence that needs only per-wire and per-bit state. That materialization
caused the observed final-metadata OOM after the circuit loaded and its native
statistics succeeded. Streaming the same recurrence removes that allocation.

The exact source is already the subject of upstream
[issue 1993](https://github.com/quantumlib/Qualtran/issues/1993) and
[streaming PR 1994](https://github.com/quantumlib/Qualtran/pull/1994).
No novelty claim is made.

The authoritative final record is [reaction_depth_receipt.json](reaction_depth_receipt.json).
It binds the actual rebuilt KMB, its native canonical text export, the official
runtime, the C++ implementation and executable, native comparisons, and
independent source review. The finalizer never reads a historical depth.

## Actual source binding

| Object | SHA256 |
|---|---|
| Rebuilt seven-anchor DQI KMB | aa5449df512d0577e1fe4e082655ed2ad73c33b60f5565c2424f0d13b557d89d |
| Native canonical KMX export | 4f5499a873ca89704f6c37b2016ef8786f739e3d9bc04a13f61a27b56c0e0e85 |
| Official Kickmix 0.1 binary | c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e |
| Streaming implementation | 530eb829b8471ba306ebbbbd1dfcf98bd1a8ffa2adef68825ee9da2189d4bb05 |
| Compiled streaming executable | c802c6418acb524cd9bfb37a99119ab9b6474dfe45da7934cee6e695c2e77914 |

The KMX has 3,299,644,504 bytes and 147,310,069 physical lines. Register
declarations account for the difference between physical lines and operations.
The scan's entire operation inventory agrees with fresh native operation
statistics, after combining guarded and unguarded variants.

The canonical export itself required 1,129,092 KiB peak RSS and 22.96 seconds.
The **7,040 KiB figure is for the streaming metadata scan**, not the export or
the full host verifier. The text export also requires approximately 3.07 GiB
of disk space. It is reproducible from the bound binary candidate and official
runtime and is kept outside the repository.

## Exact semantics

The recurrence maintains arrays \(x_q,z_q,c_b\), initialized to zero, and a
condition-depth stack initialized to \([0]\). These are the depths of the
bit-flip frame, phase-flip frame, and classical-bit dependencies in the
upstream resource model.

Each operation reads its guard depth and performs the same ordered assignments
as the pinned upstream function. The result is the maximum of the **final**
three arrays. It is not the maximum depth observed during traversal:
unconditional resets, bit stores and overwriting measurements can erase
earlier depths.

Important details preserved literally include:

- A condition-stack entry freezes the guard depth at the push, even if the
  classical bit is overwritten later.
- A stack frame makes reset, store, measurement and swap conditional even
  when its numerical depth is zero.
- Unconditional HMR overwrites its classical destination and resets both
  qubit frame depths. Conditional HMR performs the upstream maxima.
- Conditional R only bumps the X frame; it does not clear the Z frame.
- The first printed CSWAP qubit is the Fredkin control.
- The two CCX and CCZ controls map to native q_control1 and q_control2 in
  reverse printed order. The port preserves upstream update order literally.
- Z_POW is classified using the canonical decimal digits, without floating
  point conversion.
- Register declarations are metadata; they contribute no native operation.

For a prefix of \(j\) parsed native operations, let \(S_j\) be the tuple of the
three arrays and condition stack. The port and upstream recurrence have the
same initial tuple and apply the same deterministic transition for operation
\(j+1\). Induction gives equal \(S_j\) for every prefix, and hence equal final
maxima. The independent review checks the operation mapping and this argument.

State memory is
\(O(n_{\mathrm{qubits}}+n_{\mathrm{bits}}+h+L)\), where \(h\) is the maximum
condition-stack depth and \(L\) is the maximum input line length. The original
materialization additionally allocates \(O(m)\) wide operation objects for
\(m\) operations. This candidate has 900 qubits, 692,061 classical bits, and a
maximum stack size of 12 including its initial entry.

## Input contract

[reaction_depth_stream.cc](reaction_depth_stream.cc) accepts **canonical KMX
emitted by the official native runtime**. It is not a replacement parser for
arbitrary raw KMX.

That distinction matters for angles: native parsing rounds decimal Z_POW
angles to its 128-bit representation. A sufficiently tiny nonzero raw decimal
can become exactly zero. The native export emits the rounded value; the port
then checks whether all fractional decimal digits are zero. Passing an
uncanonicalized raw decimal could violate the contract.

The command requires the native qubit and classical-bit allocations and
rejects unknown operation names, malformed identifiers and out-of-range
operands. All depth calculations use unsigned 64-bit integers, agreeing with
the pinned 64-bit runtime; this source is far below overflow.

## Verification evidence

[native_comparison.json](native_comparison.json) records **118
native-versus-streaming comparisons**:

- 32 actual windows from the bound seven-anchor DQI text export, with exact
  byte-range and window hashes.
- All 15 freshly rebuilt chemistry loader circuits.
- The public inverse-square-root circuit, which supplies actual CSWAP and
  fine-grained Z rotations absent from the full DQI candidate.
- 70 small semantic breakers covering all supported nonmetadata operation
  types, local and stacked guards, erased final maxima, overwriting
  measurements, frozen condition guards, and exact angle edge cases.

The 48 actual-source cases total **1,516,757 operations**. Every compared
depth and operation inventory agrees with the official binary. The small
fixtures test implementation edge cases; they are not presented as a
performance benchmark or as a substitute for the actual-source comparisons.

[independent_review.md](independent_review.md) separately records the source
induction, parser scope, operation-order inspection and an independent set of
16 native edge checks. The full source scan and its exact inventory are in
[full_stream_result.json](full_stream_result.json).

These checks certify the metadata port within its contract. They do not
replace the separate 102,400-shot DQI phase/value verification. That replay
and its host-integration disclosure live in [../baseline_dqi/](../baseline_dqi/).

## Reproduction

Run commands from this directory. Substitute paths to the already recovered
official runtime and rebuilt candidate; use Python 3.13 for the pinned
runtime.

    g++ -O3 -std=c++20 -Wall -Wextra -Wpedantic \
      reaction_depth_stream.cc -o /path/to/reaction_depth_stream

    /usr/bin/python3.13 export_canonical.py \
      --circuit /path/to/rebuilt-v6/dqi.kmb \
      --runtime /path/to/official-data/kickmix \
      --output /path/to/rebuilt-v6/dqi.kmx \
      --receipt canonical_export.json

    /path/to/reaction_depth_stream --canonical-kmx \
      /path/to/rebuilt-v6/dqi.kmx 900 692061 > full_stream_result.json

    /usr/bin/python3.13 check_native.py \
      --runtime /path/to/official-data/kickmix \
      --streamer /path/to/reaction_depth_stream \
      --candidate-kmx /path/to/rebuilt-v6/dqi.kmx \
      --chemistry /path/to/rebuilt-v6/dfthcsos \
      --invsqrt /path/to/flouro/extracted/invsqrt.kmb \
      --work /path/to/reaction-validation \
      --receipt native_comparison.json

    /usr/bin/python3.13 finalize_receipt.py \
      --streamer /path/to/reaction_depth_stream \
      --runtime /path/to/official-data/kickmix

The finalizer checks all input hashes, operation counts, native comparison
status, and the independently reviewed implementation/executable hashes.
It writes a verified status atomically. A host integration may then replace
only the failing reaction-depth metadata call, for this bound candidate, and
must disclose the replacement. Shot inputs, seeds, simulation, predicates,
native operation statistics and pricing expressions stay under the original
host implementation.

## Primary source and license

The pinned Qualtran commit is
[f559b12af459e7e97e6c6c382434431c03b903c9](https://github.com/quantumlib/Qualtran/tree/f559b12af459e7e97e6c6c382434431c03b903c9).

- [Exact recurrence](https://github.com/quantumlib/Qualtran/blob/f559b12af459e7e97e6c6c382434431c03b903c9/kickmix/src/kickmix/circuit/circuit_util.cc)
- [Materializing wrapper and native operation mapping](https://github.com/quantumlib/Qualtran/blob/f559b12af459e7e97e6c6c382434431c03b903c9/kickmix/src/kickmix/circuit/circuit.cc)
- [Text format](https://github.com/quantumlib/Qualtran/blob/f559b12af459e7e97e6c6c382434431c03b903c9/docs/kickmix/kickmix_format.md)
- [Instruction semantics](https://github.com/quantumlib/Qualtran/blob/f559b12af459e7e97e6c6c382434431c03b903c9/docs/kickmix/kickmix_instructions.md)

Exact source snapshots and the Apache 2.0 license are retained under
[upstream/](upstream/). The source snapshots are for provenance; the C++ port
has no dependency on building Qualtran.
