"""Replay the pinned Flouro inverse once at the complete organizer shot budget.

Run with Python 3.13 and the retained organizer-compatible Kickmix binary.
Every external artifact must match the hashes in the v6 portfolio receipt.
No benchmark input, tolerance, seed rule, or shot count is patched.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path
import platform
import sys
import time


HERE = Path(__file__).resolve().parent
COMPETITION = HERE.parents[1]
SALT = "structural-mathematics-local-replay-2026-12-02"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args):
    old_path = COMPETITION / "leaderboard_run/evidence/priced_portfolio_v6.json"
    old = json.loads(old_path.read_text())
    expected_host = old["host_verifier_sha256"]["verifiers/invsqrt/verify_submission_invsqrt.py"]
    expected_circuit = old["raw_organizer_results"]["invsqrt"]["circuit_sha256"]
    host_path, runtime_dir, circuit_path = (p.resolve(strict=True)
                                           for p in (args.host, args.runtime, args.circuit))
    runtime_path = runtime_dir / "kickmix.so"
    bindings = {
        "host_verifier": (host_path, expected_host),
        "kickmix_native_runtime": (runtime_path, old["kickmix_sha256"]),
        "flouro_inverse_kmb": (circuit_path, expected_circuit),
    }
    for role, (path, expected) in bindings.items():
        if digest(path) != expected:
            raise ValueError(f"Pinned artifact mismatch: {role}")
    sys.path.insert(0, str(runtime_dir))
    import kickmix
    import numpy

    if Path(kickmix.__file__).resolve() != runtime_path:
        raise ValueError("Loaded a different Kickmix runtime")
    module_spec = importlib.util.spec_from_file_location("pinned_invsqrt_host", host_path)
    host = importlib.util.module_from_spec(module_spec)
    sys.modules[module_spec.name] = host
    module_spec.loader.exec_module(host)
    spec = host.ProblemSpecInvSqrt.for_n_p(10)
    if (spec.width, spec.max_x, spec.precision_bits, spec.shots_per_x, spec.num_shots) != (
            22, 3_133_452, 24, 64, 200_540_928):
        raise ValueError("Unexpected full-budget organizer specification")
    circuit = kickmix.Circuit.from_file(str(circuit_path))
    if host._circuit_sha256(circuit) != expected_circuit:
        raise ValueError("Canonical circuit digest differs from pinned KMB")
    started_at = datetime.now(timezone.utc).isoformat()
    started = time.monotonic()
    print(json.dumps({"status": "RUNNING_FULL_ORGANIZER_INVERSE_REPLAY",
                      "started_at_utc": started_at, "input_count": spec.max_x,
                      "shots_per_x": spec.shots_per_x, "verified_shots_requested": spec.num_shots,
                      "salt": SALT, "max_workers": args.max_workers}), flush=True)
    result = host.verify(circuit, spec, salt=SALT, batch_size=host.DEFAULT_BATCH_SIZE,
                         max_workers=args.max_workers)
    elapsed = time.monotonic() - started
    if result["status"] != "PASS" or result["verified_shots"] != spec.num_shots:
        raise ValueError("Full-budget host replay did not pass")
    for role, (path, expected) in bindings.items():
        if digest(path) != expected:
            raise ValueError(f"Pinned artifact changed during replay: {role}")
    previous = old["raw_organizer_results"]["invsqrt"]
    return {
        "status": "PASS_REPLAYED_PINNED_INVERSE_FULL_HOST_BUDGET",
        "started_at_utc": started_at,
        "finished_at_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_seconds": elapsed, "salt": SALT,
        "input_count": spec.max_x, "shots_per_x": spec.shots_per_x,
        "batch_size": host.DEFAULT_BATCH_SIZE, "max_workers": args.max_workers,
        "script_sha256": digest(Path(__file__)),
        "source_bindings": {role: {"filename": path.name, "sha256": expected}
                            for role, (path, expected) in bindings.items()},
        "prior_portfolio_receipt_sha256": digest(old_path),
        "environment": {"python": sys.version, "executable": sys.executable,
                        "numpy_version": numpy.__version__, "platform": platform.platform()},
        "raw_organizer_result": result,
        "comparison_to_retained_v6": {
            "same_salt": old["salt"] == SALT,
            "same_host_runtime_and_circuit_hashes": True,
            "all_raw_result_fields_equal": result == previous,
            "component_cost_delta": result["score"] - previous["score"],
            "mean_native_toffoli_delta": result["toffoli_count"] - previous["toffoli_count"],
        },
        "scope": "Fresh execution of the unmodified pinned organizer inverse verifier on every legal input, 64 seeded measurement shots per input. This is a local component replay, not a Kaggle score or an exhaustive proof over every possible measurement record. No separate reference-circuit module was imported or needed.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--runtime", type=Path, required=True, help="Directory containing kickmix.so")
    parser.add_argument("--circuit", type=Path, required=True)
    parser.add_argument("--max-workers", type=int, default=6)
    parser.add_argument("--output", type=Path, default=HERE / "baseline_replay.json")
    args = parser.parse_args()
    result = run(args)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2), flush=True)


if __name__ == "__main__":
    main()
