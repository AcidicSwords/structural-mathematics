# Replaying the conditional optimality results

Use the organizer's original puzzle CSV, metric notebooks and Linux Kickmix package. Keep generated circuits and CSVs outside Git. Run the shell examples from the repository root. Use fresh output paths for each replay. The exact mathematical claims and counterexamples are in [Conditional optima](CONDITIONAL_OPTIMA.md).

## Santa

Download the dated frontier with CSV SHA-256 `badb1b3bf92e1a563620712e3f45c487e920c7981ee28ba0366fc3bb68320055`. Keep its credit table and per-puzzle sources with any redistributed CSV. Set `PUZZLES`, `FRONTIER`, `SANTA_METRIC` and `RUN` to the original puzzles, public submission CSV, official notebook and a local scratch directory. The official scored dataset contains 1,000 rows. [Competition data](https://www.kaggle.com/competitions/santa-2026/data) · [Organizer notebook](https://www.kaggle.com/code/metric/santa-2026-metric?scriptVersionId=370791448) · [Frontier and contributors](https://www.kaggle.com/datasets/ishankarnick/santa-2026-frontier-programs)

```sh
S=competitions/santa-2026/certificates
c++ -O3 -std=c++17 "$S/helper_cut.cpp" -o "$RUN/helper_cut"
python "$S/helper_decisions.py" "$RUN/helper_cut" --tiny
python "$S/helper_decisions.py" "$RUN/helper_cut" --puzzles "$PUZZLES" \
  --ids scored_0892 --helpers 7 --nodes 250000000 --workers 8 --partition \
  --expect "$S/helper_frontier.json" --output "$RUN/fresh-partition.jsonl"
python "$S/helper_floor.py" "$PUZZLES" "$S/helper_frontier.json"
python -c 'import json,sys; s=json.load(open(sys.argv[1])); print(json.dumps({"scored_0892": s["scored_0892"]["upper_bound_helpers"]}))' \
  "$S/helper_frontier.json" > "$RUN/upper-witness.json"
python "$S/materialize_certified.py" "$PUZZLES" "$FRONTIER" "$RUN/santa-certified.csv" \
  --helper-witness "$RUN/upper-witness.json"
python "$S/replay_portfolios.py" "$SANTA_METRIC" "$PUZZLES" "$RUN/santa-scorer.json" \
  "$FRONTIER" "$RUN/santa-certified.csv"
python "$S/first_write_width.py" "$PUZZLES" "$RUN/santa-certified.csv" "$RUN/order-widths.json"
```

The partition compares each legal first helper and its independently recomputed visit count. To replay the 37-row batch, replace the ID and partition options with `--earlier "$S/bounded_santa.json"`. The six- and seven-helper runs used node limits 220,000 and 550,000 respectively. A participant-visible missing-target error on an emptied copy of scored_0892 serves as a scorer control. The final CSV has SHA-256 `3009b56f10ccc111db99b2d988aae162f32998a150b9d3872b0ea5afb4218b85`. [Full scorer output](santa-2026/certificates/certified_portfolio_replay.json) · [Exhaustion counts](santa-2026/certificates/helper_frontier.json)

## Quantum

Use the original six-anchor 900Q KMB, Tony Li's residual maps, the v6 portfolio and the unmodified `dfthcsos/submission.npz` from Goodpjw2008's one-norm-kink notebook. The KMB builder checks the fixed parent and maps, replays the native affine prefix and checks the generated text and binary. Its optional full-profile mode preserves the digest of the earlier seven-anchor build when that option is absent. Set `DATA` to the extracted competition data directory. Set `KMB6`, `MAPS`, `V6`, `KINK` and `QUANTUM_METRIC` to those source files and the organizer's scoring notebook. The full-shot measurements used Python 3.13, the organizer's Linux x86-64 Kickmix, NumPy, SciPy and pandas. [Competition data](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation/data) · [Six-anchor source](https://www.kaggle.com/datasets/konradbhopenottaken/qcc-light-mu-selector-dqi) · [Residual maps](https://www.kaggle.com/datasets/tonylica/quantum-ai-32-85306-task-generators) · [Chemistry parameters](https://www.kaggle.com/code/goodpjw2008/qcc-past-the-one-norm-kink-lb-33-62343) · [v6 reproduction](google-verifiable-quantum-circuit-compilation/leaderboard_run/HANDOFF.md)

```sh
Q=competitions/google-verifiable-quantum-circuit-compilation
D="$Q/dqi_research"
export PYTHONPATH="$DATA/kickmix:$DATA/verifiers:${PYTHONPATH:-}"
python "$D/build_selector.py" "$KMB6" "$MAPS" "$RUN/bounded-nine.kmb" \
  --full-profile --work-dir "$RUN"
python "$Q/leaderboard_run/assemble_full_merit.py" "$V6" "$RUN/bounded-nine.kmb" \
  "$KINK" "$RUN/quantum-full-merit.zip"
c++ -std=c++20 -O3 "$Q/observer_compilation/metadata/reaction_depth_stream.cc" -o "$RUN/depth_stream"
python "$Q/leaderboard_run/replay_portfolio.py" "$RUN/quantum-full-merit.zip" \
  --also "$V6" --data "$DATA" --metric "$QUANTUM_METRIC" \
  --receipts "$RUN/fresh-official" --stream-depth "$RUN/depth_stream"
python "$Q/leaderboard_run/paired_dqi.py" "$V6" "$RUN/paired-old.json" \
  --data "$DATA" --stream-depth "$RUN/depth_stream"
python "$Q/leaderboard_run/paired_dqi.py" "$RUN/quantum-full-merit.zip" "$RUN/paired-new.json" \
  --data "$DATA" --stream-depth "$RUN/depth_stream"
```

The scorer first runs its own sample and then evaluates each archive on all three benchmarks. The full shot divisor is one. Each result records the actual ZIP digest, full-budget costs, wall times, reference costs and environment. The optional disk setting writes exactly the SDK's canonical KMB stream to a file and computes its SHA-256 there. It checks the SDK's in-memory and disk serializations on the inverse circuit and requires the full DQI canonical digest to match the submitted member. The organizer supplies the circuit reader, input generator, physics tests, gate accounting and scoring function. The public leaderboard uses organizer-selected salts. [Organizer notebook](https://www.kaggle.com/code/metric/google-quantum-ai-metric)

The native final DQI reaction-depth diagnostic exhausted the available memory on the large circuits. The streaming option computes that integer afresh on the exact in-memory circuit's canonical KMX. It checks six disjoint native excerpts per circuit, the complete native operation counts and the host verifier source. The conventional organizer sample and the streaming run produced exactly the same three costs. The full candidate and comparison use the streaming diagnostic. The host computes all phase and restoration errors, gate counts, confidence penalties and prices. Place the temporary directory on a disk with room for the canonical exports. [Audited streaming recurrence](google-verifiable-quantum-circuit-compilation/observer_compilation/metadata/README.md)

An independent Linux rebuild from the six-anchor source checked 2,372,872,320 affine coefficients and 48,288 constant terms. It reproduced the scored DQI member with SHA-256 `d008dd7de66837a26ce38b17cc7cd0580b8724d70b0da83cced0eb6b908984cd`. The independent assembly also reproduced the complete scored ZIP with SHA-256 `b72007ba02b10eaa5613fefd3dc71d95134828c8842382090fe055b57702506b`.

The paired commands use common seed 137362 and 102,400 shots. Comparing both circuits on the same masks separates resource savings from the hash-dependent seed used for ordinary scoring. The selector stores the saved 48,288 residual bits inside an interval whose absence of native accesses through the second cut is checked during emission. It clears that interval before native use. An earlier layout with maximum bit ID 748,312 failed the file reader's cap of 699,049. The corrected circuit's maximum bit ID is 692,048.

## Independent finite and formal checks

The native trace reads two cuts of the **parent** KMX with SHA-256 `5175e9e3c4cf47de85306d65e72614f32b37edab768685bd0af57250bbff82f2`. It uses bit-packed deterministic masks in 64 lanes. The 386,496-byte capture has SHA-256 `e24e39fb555e58e7d207f80022a5d1c7960dbdb9bf2e1d2de80da84d78b20f82`. The small independent gauge verifier directly tests each pair and each residual to check the vectorized histogram.

```sh
python -c 'import kickmix,sys; kickmix.Circuit.from_file(sys.argv[1]).to_file(sys.argv[2])' \
  "$KMB6" "$RUN/parent.kmx"
c++ -std=c++17 -O3 "$D/capture_profile.cpp" -o "$RUN/capture_profile"
"$RUN/capture_profile" "$RUN/parent.kmx" "$RUN/two-cuts.bin"
python -c 'import kickmix,sys; kickmix.Circuit.from_file(sys.argv[1]).to_file(sys.argv[2])' \
  "$RUN/bounded-nine.kmb" "$RUN/candidate.kmx"
"$RUN/capture_profile" "$RUN/candidate.kmx" "$RUN/candidate-cuts.bin" --full
python "$D/gauge_optimum.py" "$MAPS" "$RUN/exact-native.json" --snapshot "$RUN/two-cuts.bin" \
  --candidate-snapshot "$RUN/candidate-cuts.bin"
python "$D/gauge_spectrum.py" "$MAPS" "$RUN/deep.json" --mask "$RUN/deep-mask.bin"
"$RUN/capture_profile" "$RUN/parent.kmx" "$RUN/deep-prefix.bin" --mask-prefix "$RUN/deep-mask.bin"
python "$D/gauge_spectrum.py" "$MAPS" "$RUN/deep-native.json" --native-prefix "$RUN/deep-prefix.bin"
python "$D/gauge_spectrum.py" "$MAPS" "$RUN/gap.json" --merit 4023 --avoid-anchors --mask "$RUN/gap-mask.bin"
"$RUN/capture_profile" "$RUN/candidate.kmx" "$RUN/gap-full.bin" --mask-full "$RUN/gap-mask.bin"
python "$D/gauge_spectrum.py" "$MAPS" "$RUN/gap-native.json" --merit 4023 --avoid-anchors \
  --native-choice "$RUN/gap-full.bin"
python "$D/gauge_spectrum.py" "$MAPS" "$RUN/chart.json" --snapshot "$RUN/two-cuts.bin" --pair-input "$RUN/pairs.bin"
c++ -std=c++17 -O3 "$D/pair_profile.cpp" -o "$RUN/pair_profile"
"$RUN/pair_profile" "$RUN/pairs.bin" 64 64 > "$RUN/short-pairs.json"
"$RUN/pair_profile" "$RUN/pairs.bin" 4024 64 > "$RUN/full-pairs.json"
python "$D/gauge_spectrum.py" "$MAPS" "$RUN/pair-checks.json" --snapshot "$RUN/two-cuts.bin" \
  --pair-result "$RUN/short-pairs.json" --pair-result "$RUN/full-pairs.json"
python "$Q/leaderboard_run/price_intervals.py" "$RUN/parent.kmx" "$RUN/candidate.kmx" "$RUN/intervals.json"
python "$D/gauge_optimum.py" "$MAPS" "$RUN/exact-uniform.json" --samples 64 --seed 244109
python -c 'import sys; sys.path.insert(0,sys.argv[1]); import gauge_optimum as g; print(g.check_small())' "$D"
python "$D/bound_gauge.py" "$MAPS"
python "$D/tail_certificate.py"
python competitions/check_search_proofs.py
python tools/verify_release.py
```

The captured samples match an independent evaluation from the public affine map. The 64 separately generated uniform profiles had maxima 9, 10 and 11 on 16, 41 and 7 masks respectively. All are finite optimizations over 16,777,216 pairs per mask. [Recorded native maxima](google-verifiable-quantum-circuit-compilation/dqi_research/full_merit_profiles.json)

To join the native results and recompute the published price thresholds, run the following after producing both paired receipts and the interval counts. The archived experiment also ran the organizer's sample with native reaction depth. Pass that fresh `reference.json` using `--native-sample` to compare all three prices exactly.

```sh
python "$Q/leaderboard_run/summarize_full_merit.py" "$RUN/fresh-official" \
  "$RUN/quantum-full-merit.zip" "$V6" "$RUN/paired-new.json" "$RUN/paired-old.json" \
  "$RUN/intervals.json" "$RUN/comparison.json" --leader 35.26648 --observed-utc 2026-12-04T06:57:01Z
```
