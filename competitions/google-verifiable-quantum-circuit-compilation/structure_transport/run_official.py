"""Run the already-downloaded organizer verifiers on source and candidate.

This script does not log in, download gated host data, or submit to Kaggle.
It runs the same public verifier entry points used in the supplied notebook.
The caller's existing host data determines the official local verification.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def extract_component(archive, directory):
    with zipfile.ZipFile(io.BytesIO(archive.read_bytes())) as z:
        required = [f"dfthcsos/angle_k_{k}.kmb" for k in range(15)] + ["dfthcsos/submission.npz"]
        if any(z.namelist().count(name) != 1 for name in required):
            raise ValueError("Archive must contain each expected component member exactly once")
        for name in required:
            target = directory / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(z.read(name))
    return directory / "dfthcsos"


def invoke(command, verifier_dir, env):
    result = subprocess.run([sys.executable] + [str(x) for x in command], cwd=verifier_dir,
                            env=env, capture_output=True, text=True, timeout=7200)
    output = result.stdout + result.stderr
    decoder = json.JSONDecoder()
    payload = None
    for i, char in enumerate(output):
        if char != "{":
            continue
        try:
            value, _ = decoder.raw_decode(output[i:])
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict) and "status" in value:
            payload = value
    return {"returncode": result.returncode, "payload": payload,
            "stdout_stderr_sha256": hashlib.sha256(output.encode()).hexdigest(),
            "failure_tail": output[-2000:] if result.returncode or payload is None else None}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--host-data", type=Path, default=ROOT.parent / "data")
    parser.add_argument("--component", choices=["chemistry", "invsqrt", "both"], default="both")
    parser.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("--output", type=Path, default=ROOT / "evidence/official_local_replay.json")
    args = parser.parse_args()
    args.host_data = args.host_data.resolve()
    if args.workers < 1:
        raise ValueError("workers must be positive")
    verifiers = args.host_data / "verifiers"
    requested = ["chemistry", "invsqrt"] if args.component == "both" else [args.component]
    paths = {"chemistry": verifiers / "dfthcsos/verify.py",
             "invsqrt": verifiers / "invsqrt/verify_submission_invsqrt.py"}
    missing = [str(paths[k]) for k in requested if not paths[k].is_file()]
    if missing:
        report = {"status": "BLOCKED_HOST_VERIFIER_NOT_PRESENT", "official_verifier_ran": False,
                  "missing": missing,
                  "next_step": "Run this same command in the compatible Linux workspace that already has the organizer data."}
    else:
        env = dict(os.environ)
        env["PYTHONPATH"] = os.pathsep.join([str(args.host_data / "kickmix"), str(verifiers)]
                                            + ([env["PYTHONPATH"]] if env.get("PYTHONPATH") else []))
        report = {"status": "OFFICIAL_LOCAL_REPLAY_COMPLETED", "official_verifier_ran": True,
                  "leaderboard_submission": False, "local_salt": "organizer default; no salt search",
                  "verifier_sha256": {k: sha(paths[k]) for k in requested}, "results": {}}
        with tempfile.TemporaryDirectory(prefix="vqcc-structure-") as tmp:
            tmp = Path(tmp)
            for task in requested:
                report["results"][task] = {}
                for variant in ("source", "candidate"):
                    if task == "chemistry":
                        artifact = ROOT / ("reference_inputs/chemistry_source.zip" if variant == "source"
                                           else "outputs/chemistry_candidate.zip")
                        component = extract_component(artifact, tmp / task / variant)
                        command = [paths[task], component]
                    else:
                        artifact = ROOT / ("reference_inputs/invsqrt.kmb" if variant == "source"
                                           else "outputs/invsqrt_dead_guard_cleanup.kmb")
                        command = [paths[task], artifact, "--max-workers", str(args.workers)]
                    value = invoke(command, verifiers, env)
                    value["artifact_sha256"] = sha(artifact)
                    report["results"][task][variant] = value
        if not all(v["returncode"] == 0 and v["payload"] and v["payload"].get("status") == "PASS"
                   for task in report["results"].values() for v in task.values()):
            report["status"] = "OFFICIAL_LOCAL_REPLAY_NOT_ALL_PASS"
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
