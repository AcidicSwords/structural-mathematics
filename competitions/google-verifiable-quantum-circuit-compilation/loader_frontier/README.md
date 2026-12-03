# Where the chemistry price can still move

**Claim.** The chemistry factorization is saturated, but its loaders are not. With every
decoded atom fixed, no refit can remove a square from every group without
exceeding 20 mHa. The normalization and the gap are already within 0.17% of their
floors. The state-preparation terms depend only on the shape. The ANGLE loaders
supply half of the Toffolis, and the published loaders use 1.6 times the counting
floor for tables of this size. To match the leaderboard leader on chemistry alone,
the forward loaders need **at most 161 ANDs per loader at J = 5**, or **317 at
J = 15** with 12 workspace qubits. The published loaders use 215 at J = 5.

This continuation is based on `research/quantum-boundary-representations` at
`a984c60`. It adds measurements only. It does not change a submission member, and
it claims no new priced score.

## What the organizer metric leaves free

`score = lambda_eff * T_total * Q_total` (verifier `dfthcsos/verify.py`).

| Term | v6 value | What sets it |
| --- | ---: | --- |
| `lambda_eff` | 46.8648 | The 20 mHa errors and the strict gap floor 3.914898 are binding. The [normalization floor](../leaderboard_run/NormalizationFloor.lean) leaves 0.17%. |
| Heuristic Toffolis | 6,422 | `SpinFreeData_V1(R, B, C, brot)`: a formula in the shape only |
| Heuristic qubits | 370 | The inner QROAM uses block size `k2 = 4`, the largest size whose workspace stays below `brot*(N-1) = 525`. The inner temporary register has 287 qubits. |
| ANGLE Toffolis | 6,450 | The executed charged gates of the 15 loaders, counted over the forward and reverse passes |
| Word qubits | 35 | `J*brot`, where J is the number of words in each batch |

## 1. With these atoms, the refit cannot remove squares

The two-body error depends on the weights only through each group's Gram matrix
`G_r = w_r w_rᵀ`. It is the Frobenius distance between `Σ_r A_rᵀ G_r A_r` and
the shifted target in the 2,926-dimensional orbital-pair space. Here `A_r` holds
the decoded projectors of group r. The same pair-space formula reproduces the
verifier's `error_2` for the measured component: 0.019999999982 against
0.019999999982. The script runs block-coordinate descent and solves each
block exactly as a positive-semidefinite truncation in an orthonormal frame of
`A_rᵀ`. Normalization and the one-body offsets are unconstrained, so each value
in the table is a lower bound for the given rank and atoms.

| Squares per group | Minimum two-body error (Hartree) | Passes 0.020 |
| ---: | ---: | --- |
| 46 (submitted) | 0.019838 | yes |
| 45 | 0.020354 | no |
| 44 | 0.021251 | no |
| 42 | 0.024285 | no |
| 38 | 0.033047 | no |
| 34 | 0.046395 | no |

The cost model prices one square at about 8.5 Toffolis, so 108 fewer squares
would have saved 7.1% of T. With fixed atoms there is no room: at 46 squares
the error slack in squared norm is only 6.4·10⁻⁶. Under uniform truncation,
removing one square from each group costs about 2.3·10⁻⁶ per group. At most two
groups could then lose one square each, about 17 Toffolis, and only before the
normalization pays for it. A useful rank reduction would need new atoms, and
therefore new loaders.

Most two-body words rotate a small amplitude. Its median is 0.032, and 21% of
words rotate less than 0.01. Changing such a word moves its atom by about
0.049 times that amplitude. The earlier [even-word experiment](../chemistry_research/README.md#trading-precision-for-a-simpler-angle-table)
already showed the price. Clearing 1,509 least-significant bits, all below an
amplitude of 0.003, raised `lambda_eff` by 1.2% after refitting. At this fit,
don't-care words therefore cost more in normalization than they could save in
loading.

## 2. The loaders are generic AND-XOR circuits

The script symbolically executes every loader over the 1,219 valid addresses
and stores each wire as a bit-packed function. Over the 15 loaders, 3,175 of
the 3,304 charged gates create a function outside the span of the earlier
ones. No charged gate is classically conditioned. Every loader uses 82
workspace qubits. The deltas loaded by circuits 1 to 14 have GF(2) rank 30 out
of 35 columns. [Per-loader census](frontier_receipt.json)

An AND-XOR circuit with k ANDs over n inputs is one of at most
`2^((n+k+1)(2k+m))` circuits that produce m outputs. For a table of m random
bits on L addresses, k below the least value with `(n+k+1)(2k+m) ≥ mL` reaches
only a vanishing share of tables. The XOR-delta tables are dense, and every row
is distinct. Their counting floor is therefore a measured diagnostic, not a
proof for these specific tables.

## 3. Batch size, the cap and the target

Each row prices one batch size J with every other v6 term unchanged. The 128-qubit cap
leaves `128 - 11 - 7J` qubits of loader workspace. The public-quality column
assumes the measured loader constant `c = 1.0409` in `c * sqrt(7J * 1219)`. The
budget column gives the ANDs per loader that would bring chemistry to the
single-component tie cost of 213,501,982. That cost corresponds to the required
cost-product ratio of 1.14432 between 33.62268 and 35.16799.

| J | Loaders | Workspace | Q | Counting floor per loader | Public quality per loader | Chemistry at public quality | Budget for the tie |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 15 | 82 | 405 | 132 (115 if old words are inputs) | 215 | 1.000 | **161** |
| 7 | 11 | 68 | 419 | 155 | 254 | 0.966 | 202 |
| 10 | 8 | 47 | 440 | 184 | 304 | 0.953 | 246 |
| 11 | 7 | 40 | 447 | 192 | 319 | 0.934 | 269 |
| 13 | 6 | 26 | 461 | 208 | 347 | 0.936 | 288 |
| 15 | 5 | 12 | 475 | 222 | 372 | **0.925** | **317** |

At the published compiler's quality, a larger batch is worth at most 7.5% of
chemistry. That raises the cost-product ratio by 8.2%, or the
geometric-mean score by 2.6%. It requires a compiler that keeps the 1.04 constant with
40 or fewer workspace qubits. The published loaders hold 82 temporary values
live, so they do not satisfy this budget. To reach the leader on chemistry
alone, the compiler must lie between the counting floor and the published
quality: 0.78·sqrt(mL) at J = 5, or 0.89·sqrt(mL) at J = 15.

## Intersections

| Branch | Overlap with this measurement |
| --- | --- |
| `research/quantum-contextual-compilation` (PR #5) | Holds the v6 receipt used for every fixed term above, and the [rank bounds](../chemistry_research/README.md#how-far-the-rank-can-fall): 290 unrestricted and 304 within the projector span. The table above adds group locality and fixed atoms. |
| `research/quantum-observer-reduction` (PR #6) | Its Gray-gauge study found 1,682 forced terminal CCX gates and 1,246 NPZ words that differ from the circuits. Here the loaders are measured as they execute. |
| `research/quantum-trajectory-compilation` (PR #7) | Contains the chemistry interface compilers. No priced chemistry change. |
| `research/quantum-boundary-representations` (PR #8) | Handles the inverse and DQI representations. Its chemistry forecasts remain unexecuted. This topic prices them and finds the open quantity: the loader AND count. |

## Reproduce

From this directory, with the host data link present. Only NumPy and the
organizer's NumPy-only `reference` and `costs_prepare` modules are imported.
The rank fits take about three minutes.

```sh
python ../chemistry_research/materialize.py /tmp/dfthcsos
python frontier.py /tmp/dfthcsos --output frontier_receipt.json
```

The receipt binds `submission.npz` SHA-256
`5dcc040397c2f2645232591147081eb4732fd75692a41d23455da20f71a9df43` and the SHA-256
of every loader. Its loaders are the published `chemistry_candidate` set, with
3,304 charged gates per pass. The batch map uses the v6 receipt. That receipt
holds 3,225 gates per pass from Aaron Flouro's refit loaders, and its source is
not stored in this repository. On the v3-archive factorization, SHA-256
`bc20b9b9…`, the same fit gives 0.019839 at 46 squares and 0.024313 at 42.
