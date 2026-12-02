"""Rebuild the pinned v6 seven-anchor DQI and replay its full organizer budget.

The existing build_selector.py is run unchanged, including its exact affine
prefix proof and every artifact digest check. The official host verifier is then
run unchanged on 102,400 distributional shots with the retained v6 salt.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory
import time


HERE = Path(__file__).resolve().parent
COMPETITION = HERE.parents[1]
SALT = "structural-mathematics-local-replay-2026-12-02"
PARENT = "3fb3bafb43fe78f55c2d3f8b8ca996dd20738f177992cef3fca227b481ffcc0f"
MAPS = "5206f9d23477f5764df929308fc8d579919b266fb4b91c40e48aade77b4e9020"
CANDIDATE = "aa5449df512d0577e1fe4e082655ed2ad73c33b60f5565c2424f0d13b557d89d"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def checked(path, expected):
    if digest(path) != expected:
        raise ValueError(f"Pinned source mismatch: {path}")


def stamp():
    return datetime.now(timezone.utc).isoformat()


def run(args):
    parent, maps, runtime, host_path = (p.resolve(strict=True)
                                       for p in (args.parent, args.maps, args.runtime, args.host))
    output = args.output.resolve()
    if output.exists() or output.is_symlink():
        raise ValueError("The requested fresh-build output already exists")
    output.parent.mkdir(parents=True, exist_ok=True)
    v6_path = COMPETITION / "leaderboard_run/evidence/priced_portfolio_v6.json"
    old = json.loads(v6_path.read_text())
    if old["member_sha256"]["dqi.kmb"] != CANDIDATE or old["salt"] != SALT:
        raise ValueError("Retained v6 DQI artifact or salt changed")
    bindings = {
        "six_anchor_parent_kmb": (parent, PARENT),
        "public_residual_maps": (maps, MAPS),
        "kickmix_native_runtime": (runtime / "kickmix.so", old["kickmix_sha256"]),
        "host_verifier": (host_path, old["host_verifier_sha256"]["verifiers/dqi/verify_submission_dqi.py"]),
    }
    for path, expected in bindings.values():
        checked(path, expected)
    builder_dir = COMPETITION / "dqi_research"
    source_hashes = {f"dqi_research/{name}": digest(builder_dir / name)
                     for name in ("build_selector.py", "verify_prefix.cpp", "extend_selector.cpp")}
    environment = dict(os.environ)
    environment["PYTHONPATH"] = str(runtime)
    build_started_at, build_started = stamp(), time.monotonic()
    print(json.dumps({"status": "BUILDING_PINNED_SEVEN_ANCHOR_DQI", "started_at_utc": build_started_at,
                      "output": str(output), "builder_modified": False}), flush=True)
    with TemporaryDirectory(prefix="dqi-build-", dir=output.parent) as directory:
        command = [sys.executable, str(builder_dir / "build_selector.py"), str(parent), str(maps),
                   str(output), "--work-dir", directory]
        process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   text=True, env=environment)
        build_output = []
        for line in process.stdout:
            build_output.append(line)
            print(line, end="", flush=True)
        return_code = process.wait()
        if return_code:
            raise RuntimeError(f"Unmodified DQI builder failed with exit code {return_code}")
    checked(output, CANDIDATE)
    prefix_reports = [json.loads(line) for line in build_output if line.startswith('{"status"')]
    if len(prefix_reports) != 1 or prefix_reports[0]["status"] != "PASS_EXACT_AFFINE_PREFIX":
        raise ValueError("Missing exact prefix proof from the actual build")
    build_receipt = {
        "status": "PASS_FRESH_PINNED_SEVEN_ANCHOR_BUILD",
        "started_at_utc": build_started_at, "finished_at_utc": stamp(),
        "elapsed_seconds": time.monotonic() - build_started,
        "candidate_sha256": CANDIDATE, "candidate_bytes": output.stat().st_size,
        "unmodified_existing_builder_used": True,
        "parent_kmx_reexported_by_existing_builder": True,
        "exact_affine_prefix": prefix_reports[0],
        "builder_sources_sha256": source_hashes,
        "input_bindings": {role: {"filename": path.name, "sha256": expected}
                           for role, (path, expected) in bindings.items()},
        "builder_stdout": "".join(build_output),
        "orchestrator_sha256": digest(Path(__file__)),
        "prior_v6_receipt_sha256": digest(v6_path),
    }
    (HERE / "build_receipt.json").write_text(json.dumps(build_receipt, indent=2) + "\n", encoding="utf-8")

    sys.path.insert(0, str(runtime))
    import kickmix
    import numpy
    if Path(kickmix.__file__).resolve() != runtime / "kickmix.so":
        raise ValueError("Loaded a different Kickmix native runtime")
    module_spec = importlib.util.spec_from_file_location("pinned_dqi_host", host_path)
    host = importlib.util.module_from_spec(module_spec)
    sys.modules[module_spec.name] = host
    module_spec.loader.exec_module(host)
    spec = host.ProblemSpecDQI.benchmark_instance()
    if (spec.m, spec.n, spec.degree, spec.r, spec.num_shots) != (4095, 70, 12, 2016, 102400):
        raise ValueError("Unexpected full-budget DQI host specification")
    verify_started_at, verify_started = stamp(), time.monotonic()
    print(json.dumps({"status": "REPLAYING_FULL_DQI_HOST_BUDGET", "started_at_utc": verify_started_at,
                      "shots": spec.num_shots, "salt": SALT, "max_workers": args.max_workers}), flush=True)
    circuit = kickmix.Circuit.from_file(str(output))
    result = host.verify(circuit, spec, salt=SALT, batch_size=host.DEFAULT_BATCH_SIZE,
                         log2_delta=host.DEFAULT_LOG2_DELTA, max_workers=args.max_workers)
    if result["status"] != "PASS" or result["verified_shots"] != 102400 or result["circuit_sha256"] != CANDIDATE:
        raise ValueError("Full host DQI replay did not establish the pinned result")
    for path, expected in bindings.values():
        checked(path, expected)
    checked(output, CANDIDATE)
    for relative, expected in source_hashes.items():
        checked(COMPETITION / relative, expected)
    return {
        "status": "PASS_FRESH_REBUILD_AND_FULL_DQI_HOST_REPLAY",
        "started_at_utc": verify_started_at, "finished_at_utc": stamp(),
        "host_replay_elapsed_seconds": time.monotonic() - verify_started,
        "salt": SALT, "batch_size": host.DEFAULT_BATCH_SIZE,
        "log2_delta": host.DEFAULT_LOG2_DELTA, "max_workers": args.max_workers,
        "orchestrator_sha256": digest(Path(__file__)),
        "build_receipt_sha256": digest(HERE / "build_receipt.json"),
        "prior_v6_receipt_sha256": digest(v6_path),
        "source_bindings": {role: {"filename": path.name, "sha256": expected}
                            for role, (path, expected) in bindings.items()},
        "rebuilt_candidate_sha256": CANDIDATE,
        "environment": {"python": sys.version, "executable": sys.executable,
                        "numpy_version": numpy.__version__, "platform": platform.platform()},
        "raw_organizer_result": result,
        "comparison_to_retained_v6": {
            "same_artifact_host_runtime_and_salt": True,
            "retained_component_cost": old["benchmarks"]["dqi"]["cost"],
            "component_cost_delta": result["score"] - old["benchmarks"]["dqi"]["cost"],
            "component_cost_exactly_equal": result["score"] == old["benchmarks"]["dqi"]["cost"],
        },
        "scope": "Fresh reproduction of the exact v6 DQI bytes followed by one unmodified full organizer-distribution replay. This is a local component result, not a Kaggle score or a universal correctness proof. The independently retained sparse-input counterexamples are unaffected.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parent", type=Path, required=True)
    parser.add_argument("--maps", type=Path, required=True)
    parser.add_argument("--runtime", type=Path, required=True)
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--max-workers", type=int, default=4)
    args = parser.parse_args()
    result = run(args)
    (HERE / "replay_receipt.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2), flush=True)


if __name__ == "__main__":
    main()
