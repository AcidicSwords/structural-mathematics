"""Public-Kickmix differential benchmark on the actual 15 chemistry loaders.

Every published address is tested with 16 measurement shots on the actual
previous-word/current-word transitions, in three counterbalanced repetitions.
An extra differential test covers arbitrary target words without assuming the
original context-dependent loaders implement generic arbitrary-target XOR.
This is simulator execution time, not quantum hardware time or official score.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import importlib.metadata
import io
import json
from pathlib import Path
import platform
import statistics
import tempfile
import time
import zipfile

import kickmix as km
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(__file__).resolve().parent


def indices(wires):
    return [int(str(q)[1:]) for q in wires]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, help="External directory containing original angle_k_N.kmb and submission.npz")
    parser.add_argument("--source-archive", type=Path, default=ROOT / "reference_inputs/chemistry_source.zip")
    parser.add_argument("--candidate-dir", type=Path, default=ROOT / "outputs/dfthcsos")
    parser.add_argument("--shots-per-address", type=int, default=16)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--output", type=Path, default=OUT / "chemistry_differential_benchmark.json")
    args = parser.parse_args()
    if args.shots_per_address < 1 or args.repeats < 1:
        parser.error("shots and repeats must be positive")
    temporary = None
    archive_raw = None
    if args.source_dir is None:
        archive_raw = args.source_archive.read_bytes()
        expected_names = {f"dfthcsos/angle_k_{k}.kmb" for k in range(15)} | {"dfthcsos/submission.npz"}
        temporary = tempfile.TemporaryDirectory(prefix="chemistry_benchmark_sources_")
        old_dir = Path(temporary.name)
        with zipfile.ZipFile(io.BytesIO(archive_raw)) as archive:
            if set(archive.namelist()) != expected_names or len(archive.namelist()) != len(expected_names):
                raise ValueError("Source ZIP has unexpected, duplicate or missing entries")
            for name in expected_names:
                (old_dir / Path(name).name).write_bytes(archive.read(name))
    else:
        old_dir = args.source_dir
    new_dir = args.candidate_dir
    shots_per_address, repeats = args.shots_per_address, args.repeats
    start = time.perf_counter()
    table_raw = old_dir.joinpath("submission.npz").read_bytes()
    with np.load(io.BytesIO(table_raw), allow_pickle=False) as table:
        angles = table["angle_words"].copy()
    assert angles.shape == (1219, 75)
    addresses = np.tile(np.arange(len(angles), dtype=np.uint64), shots_per_address)
    shots = len(addresses)
    snapshots, circuits = {}, {}
    for batch in range(15):
        candidate_file = new_dir / f"angle_k_{batch}.kmb"
        if not candidate_file.exists():
            candidate_file = new_dir / f"angle_k_{batch}.kmx"
        for name, path in (("original", old_dir / f"angle_k_{batch}.kmb"),
                           ("optimized", candidate_file)):
            raw = path.read_bytes()
            c = km.Circuit.from_file(io.BytesIO(raw), path.suffix[1:])
            snapshots[(batch, name)] = (path, raw)
            circuits[(batch, name)] = c
            # A phase-flip bit is an exact phase test for this instruction set.
            ops = Counter(line.split()[0] for line in str(c).splitlines() if line.split())
            assert set(ops) <= {"APPEND_TO_REGISTER", "REGISTER", "INFO_TAG", "X", "CX", "CCX", "Z", "CZ", "CCZ", "NEG", "HMR", "R", "SWAP", "CSWAP", "BIT_STORE0", "BIT_STORE1", "BIT_INVERT", "PUSH_CONDITION", "POP_CONDITION"}
    reports = []
    for batch in range(15):
        old, new = circuits[(batch, "original")], circuits[(batch, "optimized")]
        assert old.register_data == new.register_data
        selection = indices(old.register_data["selection"])
        words = [indices(old.register_data[f"word_{j}"]) for j in range(5)]
        assert len(selection) == 11 and all(len(w) == 7 for w in words)
        n = max(old.num_qubits, new.num_qubits)
        qubits = [km.q(q) for q in range(n)]
        timings = {"original": [], "optimized": []}
        for repeat in range(repeats):
            seed = 198373 + batch * 100 + repeat
            target_words = (np.zeros((5, shots), dtype=np.uint64) if batch == 0 else
                            angles[addresses, (batch - 1) * 5:batch * 5].T.astype(np.uint64))
            initial = np.zeros((n, shots), dtype=np.bool_)
            for bit, q in enumerate(selection):
                initial[q] = (addresses >> np.uint64(bit)) & 1
            for j, wires in enumerate(words):
                for bit, q in enumerate(wires):
                    initial[q] = (target_words[j] >> np.uint64(bit)) & 1
            loaded = initial.copy()
            for j, wires in enumerate(words):
                truth = angles[addresses, batch * 5 + j].astype(np.uint64)
                for bit, q in enumerate(wires):
                    loaded[q] = ((truth >> np.uint64(bit)) & 1).astype(bool)
            order = ("original", "optimized") if (batch + repeat) % 2 == 0 else ("optimized", "original")
            for name in order:
                simulator = km.Simulator(batch_size=shots, seed=seed)
                simulator.write_across_shots(qubits, initial)
                circuit = circuits[(batch, name)]
                times = []
                for direction, expected in (("forward", loaded), ("return", initial)):
                    then = time.perf_counter_ns()
                    simulator.do(circuit)
                    elapsed = (time.perf_counter_ns() - then) / 1e9
                    assert np.array_equal(simulator.read_across_shots(qubits), expected), (batch, repeat, name, direction, "data")
                    assert simulator.read_phase_flipped_across_shots(out=int) == 0, (batch, repeat, name, direction, "phase")
                    times.append(elapsed)
                timings[name].append({"repeat": repeat, "seed": seed,
                                      "forward_seconds": times[0], "return_seconds": times[1],
                                      "pair_seconds": sum(times)})
        # Extra arbitrary-word differential check: these loaders borrow cached
        # features from incoming words and are not generic XOR table oracles.
        arbitrary_seed = 651729 + batch
        arbitrary = initial.copy()
        rng = np.random.default_rng(arbitrary_seed)
        arbitrary_words = rng.integers(0, 128, size=(5, shots), dtype=np.uint64)
        for j, wires in enumerate(words):
            for bit, q in enumerate(wires):
                arbitrary[q] = (arbitrary_words[j] >> np.uint64(bit)) & 1
        reference_outputs = []
        for name in ("original", "optimized"):
            simulator = km.Simulator(batch_size=shots, seed=arbitrary_seed)
            simulator.write_across_shots(qubits, arbitrary)
            for direction in range(2):
                simulator.do(circuits[(batch, name)])
                values = simulator.read_across_shots(qubits)
                phase = simulator.read_phase_flipped_across_shots(out=int)
                if name == "original":
                    reference_outputs.append((values, phase))
                else:
                    assert np.array_equal(values, reference_outputs[direction][0])
                    assert phase == reference_outputs[direction][1]
        original_time = statistics.median(row["pair_seconds"] for row in timings["original"])
        optimized_time = statistics.median(row["pair_seconds"] for row in timings["optimized"])
        canonical = io.BytesIO()
        new.to_file(canonical, format="kmx")
        report = {"batch": batch,
                  "original_sha256": hashlib.sha256(snapshots[(batch, "original")][1]).hexdigest(),
                  "optimized_circuit_sha256": hashlib.sha256(snapshots[(batch, "optimized")][1]).hexdigest(),
                  "optimized_format": snapshots[(batch, "optimized")][0].suffix[1:],
                  "optimized_canonical_sha256": hashlib.sha256(canonical.getvalue()).hexdigest(),
                  "original_qubits": old.num_qubits, "optimized_qubits": new.num_qubits,
                  "original_static_toffoli_like": old.operation_statistics().num_toffoli_like,
                  "optimized_static_toffoli_like": new.operation_statistics().num_toffoli_like,
                  "original_median_pair_seconds": original_time,
                  "optimized_median_pair_seconds": optimized_time,
                  "execution_speedup": original_time / optimized_time,
                  "correctness": "all published addresses preserve exact previous/current words, selection, clean scratch and phase in both directions; extra arbitrary-word differential samples match the original data and phase",
                  "timings": timings}
        assert report["original_static_toffoli_like"] == report["optimized_static_toffoli_like"]
        reports.append(report)
        print(json.dumps({"batch": batch, "status": "PASS", "speedup": report["execution_speedup"]}), flush=True)
    for path, raw in snapshots.values():
        assert path.read_bytes() == raw, "circuit changed during benchmark"
    assert old_dir.joinpath("submission.npz").read_bytes() == table_raw
    if archive_raw is not None:
        assert args.source_archive.read_bytes() == archive_raw
    baseline = sum(row["original_median_pair_seconds"] for row in reports)
    candidate = sum(row["optimized_median_pair_seconds"] for row in reports)
    result = {"status": "PASS_ACTUAL_CHEMISTRY_DIFFERENTIAL_BENCHMARK",
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "kickmix_version": importlib.metadata.version("kickmix"),
              "kickmix_module_sha256": hashlib.sha256(Path(km.__file__).read_bytes()).hexdigest(),
              "numpy_version": np.__version__, "platform": platform.platform(),
              "table_sha256": hashlib.sha256(table_raw).hexdigest(),
              "source_archive_sha256": hashlib.sha256(archive_raw).hexdigest() if archive_raw is not None else None,
              "loaders": reports, "valid_addresses": len(angles), "shots_per_address_per_repeat": shots_per_address,
              "timing_repeats": repeats, "arbitrary_word_differential_repeats": 1,
              "directions": 2, "variants": 2,
              "total_simulated_shot_passes": len(reports) * shots * (repeats + 1) * 2 * 2,
              "sum_original_median_pair_seconds": baseline,
              "sum_optimized_median_pair_seconds": candidate,
              "aggregate_execution_speedup": baseline / candidate,
              "aggregate_execution_time_reduction_fraction": 1 - candidate / baseline,
              "official_verifier": False, "quantum_hardware_runtime_measured": False,
              "toffoli_score_changed": False,
              "elapsed_seconds_including_setup_and_checks": time.perf_counter() - start,
              "scope": "Actual public angle words and15actual loaders; all1219addresses with the stated measurement-shot and repetition counts, counterbalanced timed repeats of previous-word/current-word transitions and their return. One extra arbitrary-word differential repeat compares original vsoptimized without assuming generic XOR-table semantics. Correctness sampling complements universal rewrite proofs. Timings cover Simulator.do only and are host-specific; no official-score or quantum-hardware speedup claim."}
    protected = [old_dir / "submission.npz"] + [path for path, _ in snapshots.values()]
    if archive_raw is not None:
        protected.append(args.source_archive)
    for path in protected:
        if args.output.resolve() == path.resolve() or (args.output.exists() and args.output.samefile(path)):
            raise ValueError("Benchmark output aliases an input")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in ["status", "total_simulated_shot_passes", "aggregate_execution_speedup", "aggregate_execution_time_reduction_fraction", "elapsed_seconds_including_setup_and_checks"]}, indent=2))
    if temporary is not None:
        temporary.cleanup()


if __name__ == "__main__":
    main()
