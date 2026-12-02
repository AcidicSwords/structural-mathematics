# Independent frame-compiler review

**No remaining mathematical blocker was found in the reviewed lifetime and contextual-frame transformations, under the stated source contracts.** This review found a branch-dependent classical-write omission and two fail-closed integration gaps; the parent agent corrected them before the checks retained here. The review does not certify a full DQI submission or claim a new score improvement. [Executable review](frame_review.py) · [Source-bound results](frame_review.json)

## Corrections prompted by this review

1. `contextual_multi.source_map` originally returned only classical bits written on measurement branch zero. A bit written solely when the outcome is one could escape the later dead-output check. It now returns the union from both branches. The retained regression includes `HMR q0 b0; BIT_STORE1 b1 if b0` and verifies that a later read of `b1` is rejected.
2. `lifetime_pack` originally did not check its output stream after writing. It now flushes and fails if the output is incomplete. An independent run against `/dev/full` exits with an error and emits no success report.
3. The DQI window probe originally printed a fixed full-source hash without binding its supplied window and snapshot to that source. `capture_source_snapshot.py` now hashes the complete source before and after acquisition, hashes the compiler and its source, runs the complete conservative snapshot, and extracts the literal interval. The probe verifies the binding and all local input hashes. It also requires every removed classical bit to have an unconditional overwrite in its retained suffix; an unread bit at the end of a bounded window is not accepted as globally dead. Checking only an empty unread set is insufficient when the window ends inside a conditional scope after a path-local overwrite, so the complete overwrite-witness set must match the removed-bit set.

A dominating unconditional overwrite before every later read also restores a declared classical output at final observation. This assumes the register interface is observed at the end, as in the current receiver contract.

## Lifetime compiler: why the abstraction is sufficient

At each program point, every tracked quantum wire denotes a Boolean function of the arbitrary registered inputs and prior measurement outcomes. A fresh formal coordinate represents a new nonlinear or condition-dependent function. It need not be algebraically independent of earlier functions; treating it as independent only loses possible simplifications.

X and CNOT preserve the affine expressions exactly. A known equal-control or constant-control product reduces by a Boolean identity. An unknown product receives a fresh coordinate. A controlled swap adds the same fresh unknown difference to both target expressions, preserving their XOR. Conditional operations are simplified only when the classical abstraction establishes the needed condition for every branch.

Gaussian rebasing changes coordinates in the span of current expressions while retaining the constant direction. It does not assume the fresh functions are independent as actual functions. Thus a zero formal row proves the physical logical wire is zero on every represented trajectory. Such a wire is separable from the remaining quantum data and can release its storage. Unconditional swaps can be handled by renaming owners. The final permutation restores each declared register to its retained physical home; zero outputs reserve distinct storage before that permutation.

HMR on a known zero wire is retained, so its random record and all later uses remain present. Phase operations are preserved under the wire renaming and omitted only when a proven-zero factor makes them the identity. The argument covers every measurement outcome, including histories with conditional execution. It assumes the source obeys the native valid-reset precondition at every executed `R`; the compiler does not claim to preserve error behavior of deliberately invalid reset programs. Unsupported operations fail explicitly. The current implementation has fixed 900-qubit and 692,061-bit limits, and is not advertised as an unrestricted-size frontend.

## Contextual compiler: the quotient argument

The extracted quantum map on its exact finite chart is

```text
F(x) = A x + c + B t(x),
```

where the columns of B form an independent basis of the complete output directions. The product atoms retain their chronological truth functions; they are not assumed independent or quadratic in the original input coordinates.

If A is invertible, define W = A⁻¹B. The frame K sends the independent columns of W to distinct coordinate vectors. The other rows of K annihilate W and give quotient coordinates Qx. If every component of t(x) agrees on the whole chart with a quadratic function g(Qx), then the ambient update

```text
S(x) = x + W g(Qx)
```

is an involution: QS(x) = Qx, so the second application adds exactly the same update. In the K frame it consists of commuting shears on separate pivot coordinates, with all controls taken from the unchanged quotient coordinates. Applying A and c afterward gives the desired map on the chart.

For singular A, the implementation changes A to A′ = A + BD and changes t to t′ = t + Dx. These two changes cancel in F. It chooses D by completing the independent rows outside the B directions, then applies the same quotient construction with A′. The returned circuit is simulated again on every chart column. Failure to find a quadratic fit is a refusal in this compiler class, not evidence that no reversible implementation exists.

Removing a measured window additionally requires its clean-entry target, identical final quantum maps for both measurement outcomes, zero residual phase on the whole chart for both outcomes, and a valid overwrite/deadness witness for the union of all classical writes. The contextual quantum-map function alone is not a whole-circuit splice certificate.

## Independent checks performed

| Check | Exact coverage | Result |
| --- | --- | --- |
| Quotient-frame basis image and invertible emitted CNOT map | 651 frames, 18,042 full-cube states | Pass |
| Coupled nonlinear shears and affine completion | 32 invertible cases plus one singular completion, 1,936 full-cube states | Pass |
| Branch-only classical write followed by a live read | Both HMR outcomes | Correctly retained and rejected for removal |
| Output write failure | `/dev/full` | Nonzero exit, no success report |
| Actual accepted first DQI local replacement | All 4,096 arbitrary 12-bit prefix assignments × both local HMR outcomes = 8,192 cases | Identical quantum outputs and zero relative phase |

The small generated maps are semantic regression cases, not evidence of practical performance. The last row uses the real source interval beginning at physical line 97,664,688 and ending at 97,664,886. It binds the source-window, source-acquisition manifest, exact block, and emitted replacement hashes. The erased record `b49612` is unconditionally overwritten at line 97,665,003 before any later use. The independent interpreter uses ordinary scalar bits and a modulo-two phase, separately from the synthesis code's packed truth-table calculations.

The compiler source hashes, review code hash, helper-dependency hashes, and locally compiled binary hash are retained in `frame_review.json`. The review binary was built with:

```sh
g++ -O2 -std=c++20 trajectory_compilation/frames/lifetime_pack.cc -o lifetime_pack
PYTHONPATH=/host/kickmix python3.13 trajectory_compilation/review/frame_review.py \
  --compiler /absolute/path/lifetime_pack --window /absolute/path/dqi_first_peak_window.kmx \
  --receipt trajectory_compilation/review/frame_review.json
```

The actual local block is checked exhaustively for its declared chart and both outcomes. Full-source insertion, whole-circuit resource changes, and complete native-host acceptance remain separate obligations. No Lean build was run for this review.
