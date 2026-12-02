# Rebuild and replay of the selected v6 DQI component

The existing seven-anchor DQI artifact was freshly rebuilt from its pinned
six-anchor parent and published selector maps. The completed replay of the
actual organizer verifier passed all **102,400 shots**, with **zero value errors
and zero phase errors**, and reproduced the retained v6 cost exactly:
**305,022,355,018.39233**.

The successful entry point is [replay_checkpointed.py](replay_checkpointed.py).
It executes the original native simulation, acceptance tests and pricing. Only
the final, non-scoring `Circuit.reaction_depth()` diagnostic is supplied by a
separate, freshly verified streaming implementation of the upstream recurrence.
That disclosed memory workaround is necessary in this environment; the two
earlier attempts using the native depth call ended with exit 137 and no verdict.
This directory verifies the selected component's reproducibility and preserves
those failures. It does not introduce another decoder or improve circuit cost.

## Source and artifact contract

| Artifact | SHA-256 |
| --- | --- |
| Six-anchor parent KMB | `3fb3bafb43fe78f55c2d3f8b8ca996dd20738f177992cef3fca227b481ffcc0f` |
| Published residual maps | `5206f9d23477f5764df929308fc8d579919b266fb4b91c40e48aade77b4e9020` |
| Required seven-anchor output KMB | `aa5449df512d0577e1fe4e082655ed2ad73c33b60f5565c2424f0d13b557d89d` |
| Organizer Kickmix binary | `c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e` |
| Organizer DQI verifier | `f14274bc0943fb9769ddb01131be6063191a15009fe1caf1d4bdd9fd25194e65` |

The historical first driver, [`rebuild_and_replay.py`](rebuild_and_replay.py), invoked the existing
[`build_selector.py`](../../dqi_research/build_selector.py) **unchanged**. That
builder exports the parent to canonical KMX, checks its digest, reconstructs and
checks the seventh-anchor matrices, compiles the retained exact prefix verifier
and emitter, and requires the pinned output-text and KMB digests. It does not
offer a pre-exported-KMX option, so this replay includes the native re-export.

The completed exact affine-prefix gate checked all 2,372,872,320 binary coefficients and
48,288 constants for the actual cut at physical line 1,822,800. Its printed
receipt and the hashes of all three build sources are retained in
[`build_receipt.json`](build_receipt.json). The new KMB is 1,140,163,257 bytes.

## Completed host replay and precise scope

The host invocation uses its default benchmark instance:

- 4,095 codeword positions, 70 syndrome words, and degree-12 field elements.
- 102,400 shots in batches of 256.
- Four workers, with the original `log2_delta = -128` confidence parameter.
- Salt `structural-mathematics-local-replay-2026-12-02`.
- The unmodified circuit-hash-derived seed rule and organizer error-weight law.

The [host receipt](replay_receipt.json) has status
`PASS_FULL_DQI_HOST_REPLAY_WITH_FRESH_STREAMING_DEPTH`. Its
`raw_organizer_result` is the original host's full result dictionary, whose
status is `PASS`. It records 900 qubits, 692,061 classical bits, 147,255,924
operations, mean Toffoli count 316,111.22822265624, and reaction depth 40,915.
The cost difference from `priced_portfolio_v6.json`'s `benchmarks.dqi.cost` is
exactly zero. The retained v6 receipt reused DQI, so it has no separate DQI
entry in `raw_organizer_results`; the comparison uses the actual retained cost
and member digest.

The checkpointed runner records all 400 actual native `run_batch` returns in
[batch_checkpoints.jsonl](batch_checkpoints.jsonl). It independently reconstructs
the complete original task/seed schedule, verifies every checkpoint against
the original host scheduler's return, and requires full coverage before
allowing the final diagnostic call. The host file, its simulation, sampling,
phase/value predicates, native operation statistics and scoring expressions
remain unchanged. Its one depth call is checked by Python AST to be exactly
the final result-dictionary field, after all acceptance and pricing work.

The replacement applies only to that exact circuit object and occurs once.
It consumes the separately source-bound, freshly computed
[reaction-depth receipt](../metadata/reaction_depth_receipt.json), then restores
the native method. The metadata port scans all 147,255,924 operations and uses
the same upstream recurrence. It passed 118 native comparisons, including
48 actual-source cases totaling 1,516,757 operations. The fresh complete scan
took 30.8299 seconds and used 7,040 KiB peak RSS; those measurements describe
the metadata scan, not the full verifier. No historical depth is supplied as
input. The [metadata documentation](../metadata/README.md) states the exact
source, parser contract, independent review and known upstream issue.

The completed host replay ran from 19:48:32 to 19:53:15 UTC on 2026-12-02,
including its wait for that fresh metadata receipt. The final receipt binds
the checkpoint runner, its imported replay/helper scripts, the build receipt,
the historical v6 receipt, both interruption records, the native checkpoint
log, the streaming receipt, the circuit, the runtime and the organizer source.

This is a local organizer-distribution replay. It is not an official Kaggle
submission or a proof over every legal error word and measurement record. The
existing sparse-input failures remain part of the component's known scope;
replaying the organizer distribution does not erase those counterexamples.
See the [current handoff](../../leaderboard_run/HANDOFF.md) and the
[sparse challenge](../../leaderboard_run/evidence/sparse_portfolio.json).

## Preserved failed attempts and diagnosis

The first four-worker run through
[rebuild_and_replay.py](rebuild_and_replay.py) built the exact required KMB but
ended with exit 137 before returning a host verdict. The one-worker recovery
through [replay_built.py](replay_built.py) also ended with exit 137 before a
verdict. Neither failed run retained per-batch checkpoints, so neither is
credited with completed shots or a pass. Both are preserved in
[interrupted_replay.json](interrupted_replay.json). These two scripts remain
unchanged as historical execution sources and imported helpers; their direct
CLI routes are **not** the successful memory-bounded workflow.

The independent [metadata probe](probe_metadata.py) then loaded the circuit,
computed its native canonical digest and operation statistics, released unused
allocator pages, and was killed during the native `reaction_depth()` call.
[metadata_progress.jsonl](metadata_progress.jsonl) and
[metadata_probe_failure.json](metadata_probe_failure.json) retain that narrower
diagnosis. The process had approximately 1,141,428 KiB resident immediately
before the depth call; the environment exposed approximately 9.7 GiB RAM and no
swap. A kernel OOM event was unavailable, so the observed result is termination
at that call, not a directly captured kernel diagnosis. The upstream source
independently explains the excessive allocation by materializing all wide
operation objects before applying a recurrence that can be streamed.

## Reproduction

Use Python 3.13, NumPy 2.2.4, the pinned runtime, and a C++ compiler supporting
C++17 for the existing builder and C++20 for the metadata port. Reserve
approximately 8 GB of temporary free disk for the build and approximately
3.07 GiB for the subsequent canonical metadata export. The output KMB path must
not already exist. To reproduce the binary from the repository root, run the
same unchanged builder used by the successful retained build:

```sh
PYTHONPATH="$KICKMIX_DIRECTORY" python3.13 \
  competitions/google-verifiable-quantum-circuit-compilation/dqi_research/build_selector.py \
  "$SIX_ANCHOR_KMB" "$RESIDUAL_MAPS_TSV" "$REBUILT_V6_DIRECTORY/dqi.kmb"
```

The builder itself enforces the exact prefix proof and all pinned input/output
digests. Large intermediate KMX files are temporary and are removed by the
unchanged builder. [build_receipt.json](build_receipt.json) is the immutable
record of the completed build in this session, including its printed proof
and source hashes; running the command above does not rewrite that record.

Next follow the [metadata reproduction procedure](../metadata/README.md) on
that exact candidate to generate a fresh, verified streaming depth receipt.
Preserve the retained checkpoint log and replay receipt outside this directory
before recording a new run; the runner refuses to overwrite an existing
`batch_checkpoints.jsonl`. It checks the retained build's source/artifact
manifest and runs a new complete host verification:

```sh
python3.13 competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/baseline_dqi/replay_checkpointed.py \
  --circuit "$REBUILT_V6_DIRECTORY/dqi.kmb" \
  --runtime "$KICKMIX_DIRECTORY" \
  --host "$HOST_DQI_VERIFIER" \
  --metadata competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/metadata/reaction_depth_receipt.json \
  --max-workers 4
```

The complete raw host output is retained at `raw_organizer_result` in
`replay_receipt.json`. The final wrapper-specific pass status is written only
after full native coverage, acceptance, exact seed/return matching and the
bound fresh metadata replacement have succeeded. Its provenance embeds the
earlier interrupted attempts rather than treating them as successes.
