#!/usr/bin/env python3
"""Build and fresh-kernel replay the isolated competition proof, with bindings."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-env", type=Path, default=REPO / "formal")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--out", type=Path, default=HERE / "formal_evidence")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    bindings = {}
    for name in ("lean-toolchain", "lake-manifest.json"):
        data = (REPO / "formal" / name).read_bytes()
        if (args.mathlib_env / name).read_bytes() != data:
            raise ValueError("External build environment differs from pinned " + name)
        bindings["formal/" + name] = hashlib.sha256(data).hexdigest()
    source = HERE / "LatentCompilation.lean"
    raw = source.read_bytes()
    bindings["LatentCompilation.lean"] = hashlib.sha256(raw).hexdigest()
    started = time.perf_counter()
    version = subprocess.run([args.lake, "env", "lean", "--version"], cwd=args.mathlib_env,
                             capture_output=True, text=True, check=True).stdout.strip()
    run = subprocess.run([args.lake, "env", "lean", str(source)], cwd=args.mathlib_env,
                         capture_output=True, text=True)
    transcript = run.stdout + run.stderr
    (args.out / "axioms_and_kernel.log").write_text(transcript, encoding="utf-8")
    match = re.search(r"PASS_FRESH_KERNEL_REPLAY: (\d+) latent-compilation declarations", transcript)
    if run.returncode or not match or "sorryAx" in transcript:
        raise RuntimeError(f"Lean proof/replay failed (exit {run.returncode}); inspect retained transcript")
    if source.read_bytes() != raw:
        raise RuntimeError("Proof source changed during verification")
    report = {"status": "PASS_LATENT_COMPILATION_FORMAL", "lean_version": version,
              "project_declarations_replayed": int(match.group(1)),
              "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
              "bindings": bindings,
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "transcript_sha256": hashlib.sha256(transcript.encode()).hexdigest(),
              "elapsed_seconds": time.perf_counter() - started,
              "scope": "General covariance floor, attaining-source global optimality, bounded improvement, constraint antitonicity, coherent span extension, exceptional-fiber receiver equivalence and zero-fiber scaling. The numerical and circuit source bindings are checked separately by the exact Python checkers. No complete Python implementation or competition circuit is formalized by these lemmas."}
    (args.out / "result.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
