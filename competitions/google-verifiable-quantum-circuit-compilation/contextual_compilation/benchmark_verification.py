"""Sequential same-artifact comparison of complete ideal-gate checks.

Both pipelines use the all-record theorem. The baseline adds the older actual
Kickmix sampled phase pass, once per input; the new pipeline adds the packed
exact zero-record phase pass. Each covers all inputs and outcomes in conjunction
with its record certificate. This is a local engineering benchmark, not Kaggle's
official metric or a quantum-gate saving.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import time

import certify_invsqrt as complete

ROOT = Path(__file__).resolve().parent
OLD_SOURCE = ROOT / "invsqrt/scripts/check_circuit.py"
spec = importlib.util.spec_from_file_location("old_kickmix_phase_check", OLD_SOURCE)
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)


def benchmark(path):
    raw = Path(path).read_bytes()
    source = Path(__file__).read_bytes()
    started = time.perf_counter()
    baseline_records = complete.records.check_file(path)
    baseline_phase = old.check(Path(path), exhaustive=True, batch_size=16384, seed=20261202)
    baseline_seconds = time.perf_counter() - started
    candidate = complete.certify(path)
    digest = hashlib.sha256(raw).hexdigest()
    if not (digest == baseline_records["circuit_sha256"]
            == baseline_phase["sha256"] == candidate["circuit_sha256"]):
        raise ValueError("benchmark did not check identical artifacts")
    if Path(path).read_bytes() != raw or Path(__file__).read_bytes() != source:
        raise ValueError("benchmark source changed")
    return {"status": "PASS_SEQUENTIAL_COMPLETE_VERIFICATION_BENCHMARK",
            "official_verifier": False, "circuit_sha256": digest,
            "order": ["record certificate plus sampled phase pass", "record certificate plus packed exact phase pass"],
            "both_cover_all_inputs_and_all_outcomes": True,
            "input_count": candidate["input_count"],
            "baseline_seconds": baseline_seconds, "candidate_seconds": candidate["seconds"],
            "measured_speedup": baseline_seconds / candidate["seconds"],
            "baseline_record_certificate": baseline_records,
            "baseline_phase_certificate": baseline_phase,
            "candidate_certificate": candidate,
            "benchmark_sha256": hashlib.sha256(source).hexdigest(),
            "limits": "One sequential paired run on the reported host; both pipelines include the identical symbolic all-record method. Timings are not universal, not compared with a current public author's private proof engine, and not quantum or official leaderboard gains."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("circuit", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.resolve() in {args.circuit.resolve(), Path(__file__).resolve(), OLD_SOURCE.resolve()}:
        parser.error("output aliases a protected source")
    result = benchmark(args.circuit)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in ("status", "input_count", "baseline_seconds", "candidate_seconds", "measured_speedup")}, indent=2))
