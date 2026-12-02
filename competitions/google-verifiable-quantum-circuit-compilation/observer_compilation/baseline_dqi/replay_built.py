"""Resume the full DQI host gate from the completed, source-bound exact build.

Uses one worker by default to fit the current memory limit. The interrupted
four-worker attempt is retained explicitly; no earlier full PASS is inferred.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
from pathlib import Path
import platform
import sys
import time

from rebuild_and_replay import CANDIDATE, COMPETITION, HERE, SALT, checked, digest, stamp


def run(args):
    circuit_path, runtime, host_path = (p.resolve(strict=True)
                                       for p in (args.circuit, args.runtime, args.host))
    build_path = HERE / "build_receipt.json"
    build = json.loads(build_path.read_text())
    if build["status"] != "PASS_FRESH_PINNED_SEVEN_ANCHOR_BUILD" or build["candidate_sha256"] != CANDIDATE:
        raise ValueError("A successful pinned fresh build is required before replay")
    checked(HERE / "rebuild_and_replay.py", build["orchestrator_sha256"])
    for relative, expected in build["builder_sources_sha256"].items():
        checked(COMPETITION / relative, expected)
    v6_path = COMPETITION / "leaderboard_run/evidence/priced_portfolio_v6.json"
    checked(v6_path, build["prior_v6_receipt_sha256"])
    old = json.loads(v6_path.read_text())
    bindings = {
        "kickmix_native_runtime": (runtime / "kickmix.so", old["kickmix_sha256"]),
        "host_verifier": (host_path, old["host_verifier_sha256"]["verifiers/dqi/verify_submission_dqi.py"]),
        "rebuilt_seven_anchor_kmb": (circuit_path, CANDIDATE),
    }
    for path, expected in bindings.values():
        checked(path, expected)
    interrupted_path = HERE / "interrupted_replay.json"
    interrupted = json.loads(interrupted_path.read_text())
    if interrupted["status"] != "INTERRUPTED_NO_HOST_VERDICT" or interrupted["raw_host_result_available"]:
        raise ValueError("Interrupted run provenance is inconsistent")
    sys.path.insert(0, str(runtime))
    import kickmix
    import numpy
    if Path(kickmix.__file__).resolve() != runtime / "kickmix.so":
        raise ValueError("Loaded a different native runtime")
    module_spec = importlib.util.spec_from_file_location("resumed_dqi_host", host_path)
    host = importlib.util.module_from_spec(module_spec)
    sys.modules[module_spec.name] = host
    module_spec.loader.exec_module(host)
    spec = host.ProblemSpecDQI.benchmark_instance()
    if (spec.m, spec.n, spec.degree, spec.r, spec.num_shots) != (4095, 70, 12, 2016, 102400):
        raise ValueError("Unexpected full host benchmark instance")
    started_at, started = stamp(), time.monotonic()
    print(json.dumps({"status": "RUNNING_RESUMED_FULL_DQI_HOST_REPLAY", "started_at_utc": started_at,
                      "requested_shots": 102400, "max_workers": args.max_workers,
                      "unchanged_salt": SALT}), flush=True)
    circuit = kickmix.Circuit.from_file(str(circuit_path))
    result = host.verify(circuit, spec, salt=SALT, batch_size=host.DEFAULT_BATCH_SIZE,
                         log2_delta=host.DEFAULT_LOG2_DELTA, max_workers=args.max_workers)
    if result["status"] != "PASS" or result["verified_shots"] != 102400 or result["circuit_sha256"] != CANDIDATE:
        raise ValueError("The complete pinned host gate did not pass")
    for path, expected in bindings.values():
        checked(path, expected)
    return {
        "status": "PASS_FRESH_REBUILD_AND_FULL_DQI_HOST_REPLAY",
        "started_at_utc": started_at, "finished_at_utc": stamp(),
        "host_replay_elapsed_seconds": time.monotonic() - started,
        "salt": SALT, "batch_size": host.DEFAULT_BATCH_SIZE,
        "log2_delta": host.DEFAULT_LOG2_DELTA, "max_workers": args.max_workers,
        "resume_script_sha256": digest(Path(__file__)),
        "build_orchestrator_sha256": digest(HERE / "rebuild_and_replay.py"),
        "build_receipt_sha256": digest(build_path),
        "prior_v6_receipt_sha256": digest(v6_path),
        "interrupted_attempt_receipt_sha256": digest(interrupted_path),
        "interrupted_attempt": interrupted,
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
        "scope": "Fresh exact v6 DQI rebuild, then one completed full organizer-distribution replay. The earlier four-worker attempt ended with exit 137 and yielded no verdict; this one-worker run retains the full shot budget, source, seed rule, salt and sampling law. Local component evidence only, not a Kaggle score or universal correctness proof; sparse-input counterexamples remain applicable.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuit", type=Path, required=True)
    parser.add_argument("--runtime", type=Path, required=True)
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--max-workers", type=int, default=1)
    args = parser.parse_args()
    result = run(args)
    (HERE / "replay_receipt.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2), flush=True)


if __name__ == "__main__":
    main()
