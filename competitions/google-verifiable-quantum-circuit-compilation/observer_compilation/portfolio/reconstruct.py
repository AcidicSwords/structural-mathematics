"""Assemble the already rebuilt v6 components and bind their three fresh replays.

This checks existing host receipts and file bytes; it does not rerun the hosts,
refit parameters, introduce an optimization, or submit anything to Kaggle.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
OBSERVER = HERE.parent
EVENT = OBSERVER.parent
sys.path.insert(0, str(EVENT / "leaderboard_run"))
from assemble_portfolio import assemble
from rebuild_v6 import verify


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inverse", type=Path, required=True)
    parser.add_argument("--dqi", type=Path, required=True)
    parser.add_argument("--chemistry", type=Path, required=True)
    parser.add_argument("--flouro-notice", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists() or args.receipt.exists():
        raise FileExistsError("Use new output and receipt paths; prior evidence is preserved")

    original_path = EVENT / "leaderboard_run/evidence/priced_portfolio_v6.json"
    original = json.loads(original_path.read_text())
    paths = {
        "invsqrt": OBSERVER / "inverse/baseline_replay.json",
        "dqi": OBSERVER / "baseline_dqi/replay_receipt.json",
        "dfthcsos": OBSERVER / "baseline/chemistry_v6_replay.json",
    }
    required_shots = {"invsqrt": 200540928, "dqi": 102400, "dfthcsos": 78016}
    raw, receipt_bindings = {}, {}
    for key, path in paths.items():
        receipt = json.loads(path.read_text())
        result = receipt["raw_organizer_result"]
        accepted_status = {
            "invsqrt": "PASS_REPLAYED_PINNED_INVERSE_FULL_HOST_BUDGET",
            "dqi": "PASS_FULL_DQI_HOST_REPLAY_WITH_FRESH_STREAMING_DEPTH",
            "dfthcsos": "PASS_FRESH_V6_CHEMISTRY_REBUILD_AND_FULL_ORGANIZER_REPLAY",
        }[key]
        if receipt["status"] != accepted_status or result["status"] != "PASS":
            raise ValueError(f"{key}: fresh host replay did not pass")
        if receipt["salt"] != original["salt"]:
            raise ValueError(f"{key}: salt differs from retained v6")
        if result["verified_shots"] != required_shots[key]:
            raise ValueError(f"{key}: fresh host replay has the wrong shot budget")
        if not math.isfinite(result["score"]) or result["score"] <= 0:
            raise ValueError(f"{key}: invalid host cost")
        digest_key = "submission_sha256" if key == "dfthcsos" else "circuit_sha256"
        expected_digest = (original["raw_organizer_results"][key][digest_key]
                           if key == "dfthcsos" else original["member_sha256"][key + ".kmb"])
        if result[digest_key] != expected_digest:
            raise ValueError(f"{key}: host replay used different submitted bytes")
        if not math.isclose(result["score"], original["benchmarks"][key]["cost"], rel_tol=1e-12, abs_tol=0):
            raise ValueError(f"{key}: fresh cost differs materially from retained v6")
        raw[key] = result
        receipt_bindings[key] = {"path": str(path.relative_to(OBSERVER)), "sha256": sha(path)}

    members = {"invsqrt.kmb": args.inverse, "dqi.kmb": args.dqi}
    for name in original["member_sha256"]:
        if name.startswith("dfthcsos/"):
            members[name] = args.chemistry / Path(name).name
    actual = {name: sha(path) for name, path in members.items()}
    for name, digest in actual.items():
        if digest != original["member_sha256"][name]:
            raise ValueError(f"{name}: rebuilt component differs from v6")

    args.output.parent.mkdir(parents=True, exist_ok=True)
    upstream = EVENT / "structure_transport"
    with TemporaryDirectory(dir=args.output.parent) as tmp:
        notice = Path(tmp) / "NOTICE"
        shutil.copyfile(upstream / "phase/UPSTREAM_NOTICE.txt", notice)
        notices = [notice, upstream / "LICENSE", upstream / "NOTICE.md",
                   args.flouro_notice, EVENT / "leaderboard_run/CHANGES.md"]
        assemble(args.inverse, args.dqi, args.chemistry, notices, args.output)
    archive = verify(args.output, original)
    if not archive["matches_recorded_zip"]:
        raise ValueError("Member hashes match, but compressed archive differs from retained v6")

    ratios = {key: original["reference_costs"][key] / value["score"] for key, value in raw.items()}
    score = math.prod(ratios.values()) ** (1 / 3)
    result = {
        "status": "PASS",
        "script_sha256": sha(Path(__file__)),
        "retained_v6_receipt_sha256": sha(original_path),
        "fresh_replay_receipts": receipt_bindings,
        "salt": original["salt"],
        "raw_organizer_results": raw,
        "reference_costs": original["reference_costs"],
        "cost_ratios": ratios,
        "fresh_geometric_mean": score,
        "retained_geometric_mean": original["geometric_mean"],
        "geometric_mean_difference": score - original["geometric_mean"],
        "archive": {**archive, "bytes": args.output.stat().st_size,
                    "path": str(args.output.resolve())},
        "member_sha256": original["member_sha256"],
        "scope": "Fresh component replays and exact reconstruction of retained v6; DQI uses the explicitly recorded streaming reaction-depth diagnostic, with native simulation, host acceptance and score unchanged. No new optimization or Kaggle submission",
    }
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "fresh_geometric_mean": score, **archive}, indent=2))


if __name__ == "__main__":
    main()
