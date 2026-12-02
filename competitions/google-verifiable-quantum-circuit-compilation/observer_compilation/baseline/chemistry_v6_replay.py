"""Hash-check, rebuild, and fully replay the retained v6 chemistry component."""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time
import zlib


def sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def save(path, receipt):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(receipt, indent=2) + "\n")


def replay(data: Path, source: Path, output: Path, receipt_path: Path):
    event = Path(__file__).resolve().parents[2]
    retained_path = event / "leaderboard_run/evidence/priced_portfolio_v6.json"
    floor_path = event / "leaderboard_run/evidence/normalization_floor.json"
    retained = json.loads(retained_path.read_text())
    floor = json.loads(floor_path.read_text())
    receipt = {
        "status": "STARTED", "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "retained_v6_receipt_sha256": sha(retained_path),
        "retained_normalization_floor_receipt_sha256": sha(floor_path),
        "script_sha256": sha(Path(__file__)),
        "paths": {"organizer_data": str(data), "public_source": str(source), "rebuilt_component": str(output)},
        "salt": retained["salt"], "shots_per_address": 64,
        "verification_shot_divisor": 1, "explicit_seed_override": None,
        "environment": {"python": sys.version, "python_executable": sys.executable,
                        "zlib": zlib.ZLIB_RUNTIME_VERSION,
                        "OPENBLAS_NUM_THREADS": os.environ.get("OPENBLAS_NUM_THREADS")},
    }
    save(receipt_path, receipt)
    try:
        expected_host = dict(retained["host_verifier_sha256"])
        expected_host["kickmix/kickmix.so"] = retained["kickmix_sha256"]
        expected_host["verifiers/dfthcsos/FeMoCo76o113e.fcidump"] = floor["fcidump_sha256"]
        expected_host["verifiers/dfthcsos/FeMoCo76o113e.fixed_shifts.npz"] = floor["fixed_shifts_sha256"]
        hashes = {}
        for relative, expected in expected_host.items():
            path = data / relative
            actual = sha(path)
            if actual != expected:
                raise ValueError(f"Organizer hash mismatch: {relative}: {actual} != {expected}")
            hashes[relative] = {"sha256": actual, "bytes": path.stat().st_size}
        receipt["organizer_files"] = hashes
        receipt["status"] = "ALL_ORGANIZER_HASHES_MATCH_RETAINED_EVIDENCE"
        save(receipt_path, receipt)
        print(json.dumps({"stage": receipt["status"], "files": len(hashes)}), flush=True)
        sys.path[:0] = [str(data / "kickmix"), str(data / "verifiers"), str(event / "chemistry_research")]
        import numpy as np
        import scipy
        import kickmix
        from aaron_refit import build
        from dfthcsos.verify import verify
        receipt["environment"].update({"numpy": np.__version__, "scipy": scipy.__version__,
                                        "kickmix_reported_version": kickmix.__version__,
                                        "kickmix_loaded_path": kickmix.__file__,
                                        "kickmix_loaded_sha256": sha(Path(kickmix.__file__))})
        if sha(Path(kickmix.__file__)) != retained["kickmix_sha256"]:
            raise ValueError("Loaded Kickmix is not the verified runtime binary")
        receipt["builder_inputs"] = {name: sha(event / "chemistry_research" / name)
                                     for name in ("aaron_refit.py", "aaron_refit.npz", "aaron_experiments.json")}
        receipt["public_source_files"] = {path.name: sha(path) for path in sorted(source.iterdir()) if path.is_file()}
        started = time.perf_counter()
        receipt["build"] = build(source, output, data)
        receipt["build_seconds"] = time.perf_counter() - started
        reconstructed = {}
        for relative, expected in retained["member_sha256"].items():
            if not relative.startswith("dfthcsos/"):
                continue
            path = output / Path(relative).name
            actual = sha(path)
            if actual != expected:
                raise ValueError(f"Rebuilt component differs from v6: {relative}")
            reconstructed[path.name] = actual
        if len(reconstructed) != 16:
            raise ValueError("Expected exactly the retained 16 chemistry files")
        receipt["rebuilt_member_sha256"] = reconstructed
        receipt["status"] = "ALL_16_CHEMISTRY_FILES_MATCH_V6_BYTE_FOR_BYTE"
        save(receipt_path, receipt)
        print(json.dumps({"stage": receipt["status"], "seconds": receipt["build_seconds"]}), flush=True)
        started = time.perf_counter()
        result = verify(output, shots_per_address=64, salt=retained["salt"])
        receipt["verify_seconds"] = time.perf_counter() - started
        receipt["raw_organizer_result"] = result
        expected = retained["raw_organizer_results"]["dfthcsos"]
        for key in ("status", "toffoli_count", "num_qubits", "brot", "batch_size", "num_circuits",
                    "reaction_depth", "num_ops", "verified_shots", "submission_sha256"):
            if result[key] != expected[key]:
                raise ValueError(f"Retained discrete verifier result changed: {key}")
        score_delta = result["score"] - expected["score"]
        receipt["comparison_to_retained_v6"] = {
            "retained_cost": expected["score"], "replayed_cost": result["score"],
            "absolute_cost_difference": score_delta,
            "relative_cost_difference": score_delta / expected["score"],
            "same_float_cost": result["score"] == expected["score"],
            "all_discrete_fields_equal": True,
            "metric_differences": {key: result["metrics"][key] - expected["metrics"][key]
                                   for key in ("error_1", "error_2", "Lambda", "E_SOS", "E_gap", "lambda_eff")},
        }
        if not math.isclose(result["score"], expected["score"], rel_tol=1e-12, abs_tol=1e-6):
            raise ValueError("Replayed cost materially differs from the retained floating result")
        receipt["status"] = "PASS_FRESH_V6_CHEMISTRY_REBUILD_AND_FULL_ORGANIZER_REPLAY"
        receipt["completed_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        receipt["scope"] = "Fresh chemistry component rebuild and one full official verifier run, using recorded digest-derived salt. No new algorithm, gain or Kaggle result is claimed. Old receipts remain unchanged."
        save(receipt_path, receipt)
        print(json.dumps({"stage": receipt["status"], "score": result["score"],
                          "verified_shots": result["verified_shots"], "score_difference": score_delta,
                          "verify_seconds": receipt["verify_seconds"]}), flush=True)
        return receipt
    except Exception as error:
        receipt["status"] = "FAILED"
        receipt["error"] = {"type": type(error).__name__, "message": str(error)}
        save(receipt_path, receipt)
        raise


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--destination", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    replay(args.data.resolve(), args.source.resolve(), args.destination.resolve(), args.receipt.resolve())
