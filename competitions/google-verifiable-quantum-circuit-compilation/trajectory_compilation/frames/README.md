# Exact frames, lifetime packing, and reachable quotient compilation

This directory operates on actual canonical competition assembly. It has
**not reduced the complete DQI width below 900 or its charged cost**.

## Whole-source lifetime analysis

`lifetime_pack.cc` assigns physical storage to live logical values. It tracks
exact known zeros, logical permutations, frozen classical guards, and an
optional conservative affine abstraction. A nonlinear result introduces a
fresh formal Boolean function; the compiler never assumes those functions
are independent. Gaussian rebasing preserves all formal linear identities.
Thus a formal zero proves an actual zero, while a nonzero formal row need
not be an independent or nonzero actual function.

The compiler preserves measurement records, phases, and final declared
register placement. Its contract assumes valid canonical source execution,
including the native clean-reset precondition for R. It is not a validator
for deliberately invalid reset programs. Unsupported operations, malformed
condition scopes, source read failures, and output write failures are refused.

The complete source is the current v6 DQI KMX, SHA-256
`4f5499a873ca89704f6c37b2016ef8786f739e3d9bc04a13f61a27b56c0e0e85`:

| Measurement | Result |
|---|---:|
| Source bytes | 3,299,644,504 |
| Physical text lines | 147,310,069 |
| Required physical qubits after this pass | 900 |
| Entries at the 900-value peak | 682 |
| Unconditional SWAPs implemented by renaming | 155,663 |
| Known-zero control operations omitted | 17,891 |
| Logical zero-lifetime releases | 46,788 |
| Affine rebases | 1,540 |

The free-operation reductions are not T-count savings. Some omitted charged
instructions were under provably false guards and already contributed zero
to the executed metric. The absence of a width reduction is the important
whole-circuit result.

`check_lifetime_pack.py` independently enumerates 364 input/measurement
branches across ten semantic cases, in literal and affine modes. These are
compiler semantics tests, not constructed performance benchmarks.
`semantic_checks.json` binds the current executable and checker.

## An exact local replacement using the earlier trajectory

At one-based source line 97,664,350, the complete conservative analysis
certifies that only twelve wires in the relevant 30-wire support can be
nonzero. The actual 338-line prefix gives a complete local chart by
enumerating all 4,096 assignments to those twelve wires. They may be
correlated with each other, the remaining circuit, and earlier records;
universal coverage of this local cube does not require independence.

`contextual_multi.py` implements the quotient-invariant reversible-extension
construction in [THEORY.md](../THEORY.md). The source map retains the actual
chronological product functions rather than pretending that intermediate
products are independent or quadratic in the original input.

| Literal source interval, inclusive | Outcome |
|---|---|
| 97,664,688–97,664,886 | Exact complete-chart replacement; one CCX before and after; no temporary q340 lifetime; both HMR outcomes have zero residual phase; b49612 overwritten before every later use |
| 97,664,887–97,665,388 | Both measurement phases cancel, but no quadratic representative in the tested common quotient/completions |
| 97,665,389–97,665,970 | Refused: the outcome-1 residual phase is nonzero on 4,095 of 4,096 points; its record also has a later consumer |

The first replacement has 87 emitted gates. It is a source-bound local
compiler result. Other peak intervals still exist, so neither a 899-qubit
complete circuit nor a charged DQI gain follows.

The generic synthesis fields `paid_before` and `paid_after` count source CCX
product atoms and emitted CCX gates, respectively. They do not include
source CCZ phase gates or constitute native pricing. The retained accepted
DQI block has no paid phase gates, so its displayed one-to-one count is
correct. Any broader splice still needs complete branch-aware pricing.

### Fail-closed integration conditions

`source_binding.json` is produced by `capture_source_snapshot.py`. Acquisition
checks the full canonical hash, runs the actual affine compiler, extracts
the literal source interval, and checks that source/compiler bytes remained
unchanged. `first_dqi_snapshot.json` retains the complete formal rows at the
boundary. The local probe checks both input hashes against this manifest;
its output cannot simply assert the expected full-source digest for an
arbitrary supplied snippet.

`source_map` reports the union of classical writes on **both** measurement
branches. Its caller requires a dominating unconditional overwrite before
every later read of each removed record. Because the available suffix is
only a window, `probe_dqi_context.py` refuses any bit left merely unread at
the window's end. Final-only registered classical outputs are also preserved
by the dominating overwrite. The independent review's branch-only-write
breaker is retained in `../review/`.

## Reproduction

Run from this directory with the recovered data paths. Python synthesis
imports the exact inverse interpreter and the pinned Kickmix runtime, so use
Python 3.13 with that module on `PYTHONPATH`.

```bash
g++ -O3 -std=c++17 lifetime_pack.cc -o "$VQCC_RUN/lifetime_pack"
python check_lifetime_pack.py --compiler "$VQCC_RUN/lifetime_pack" \
  --receipt "$VQCC_RUN/semantic_checks.json"
python capture_source_snapshot.py \
  --source "$VQCC_DATA/rebuilt-v6/dqi.kmx" \
  --expected-source-sha256 4f5499a873ca89704f6c37b2016ef8786f739e3d9bc04a13f61a27b56c0e0e85 \
  --compiler "$VQCC_RUN/lifetime_pack" --snapshot-line 97664350 \
  --snapshot "$VQCC_RUN/snapshot.json" \
  --window-first 97660000 --window-last 97675000 \
  --window "$VQCC_RUN/window.kmx" --binding "$VQCC_RUN/binding.json"
python3.13 probe_dqi_context.py \
  --window "$VQCC_RUN/window.kmx" --snapshot "$VQCC_RUN/snapshot.json" \
  --binding "$VQCC_RUN/binding.json" --receipt "$VQCC_RUN/local.json" \
  --work "$VQCC_RUN/candidates"
```

The literal source window and complete DQI circuit remain in the recovered
data workspace; the acquisition script reconstructs the window from the
hash-bound source. Candidate instructions are also retained in
`dqi_local_context.json`.
