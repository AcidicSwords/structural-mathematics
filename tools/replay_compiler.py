"""Replay independent source, certificate, and optional ground query through pinned Lean."""
import argparse
from functools import lru_cache
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
MODULE = "SpectralCertificates.CompilerCodes"
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
REPLAY_TIMEOUT_SECONDS = 180


class Refused(ValueError):
    pass


class Unresolved(RuntimeError):
    pass


def build():
    proc = subprocess.run(["lake", "build", MODULE], cwd=FORMAL, capture_output=True, encoding="utf-8")
    if proc.returncode:
        raise RuntimeError("Compiler replay module failed to build:\n" + proc.stdout + proc.stderr)


def checked_axioms(transcript):
    target = "SpectralCertificates.CompilerFrontend.replayed"
    match = re.search(r"'" + re.escape(target) + r"' depends on axioms:\s*\[([^\]]*)\]", transcript)
    if match is None:
        raise RuntimeError("Missing kernel axiom report for the applied compiler result")
    axioms = sorted(name.strip() for name in match[1].split(",") if name.strip())
    if set(axioms) - PERMITTED:
        raise RuntimeError(f"Unexpected axioms on compiler replay: {axioms}")
    return axioms


@lru_cache(maxsize=1)
def lean_environment():
    """Ask the pinned project for the real executable and its import paths.

    Starting Lean itself lets the timeout terminate the checker on Windows too.
    """
    names = ("LEAN", "LEAN_PATH", "LEAN_SYSROOT", "PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH")
    read = "import json,os; print(json.dumps({k:os.environ[k] for k in " + repr(names) + " if k in os.environ}))"
    proc = subprocess.run(["lake", "env", sys.executable, "-c", read], cwd=FORMAL,
                          capture_output=True, encoding="utf-8")
    if proc.returncode:
        raise RuntimeError("Cannot read the pinned Lean environment:\n" + proc.stdout + proc.stderr)
    paths = json.loads(proc.stdout)
    if not Path(paths.get("LEAN", "")).is_file():
        raise RuntimeError("The project did not provide its pinned Lean executable")
    return paths


def run_manifest(folder, manifest, timeout):
    manifest_path = folder / "manifest.json"
    manifest_path.write_text(json.dumps(manifest, ensure_ascii=True), encoding="utf-8")
    paths = lean_environment()
    env = dict(os.environ, **paths, STRUCTURAL_COMPILER_REPLAY_INPUTS=str(manifest_path))
    try:
        proc = subprocess.run([paths["LEAN"], "ReplayCompiler.lean"], cwd=FORMAL, env=env,
                              capture_output=True, encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired as error:
        raise Unresolved(f"Lean exceeded the {timeout}-second replay allowance") from error
    transcript = proc.stdout + proc.stderr
    if proc.returncode and any(token in transcript.lower() for token in (
            "out of memory", "maximum number of heartbeats", "maximum recursion depth",
            "stack overflow", "deterministic) timeout")):
        raise Unresolved("Lean exceeded its checking resources:\n" + transcript)
    return proc.returncode, transcript


def replay_batch(jobs, *, timeout=REPLAY_TIMEOUT_SECONDS):
    """Preserve exact input bytes, then have the Lean frontend open every snapshot.

    The boolean on each job specifies which verdict the kernel must prove. The
    public replay command always requires the positive verdict.
    """
    if not jobs:
        raise ValueError("Expected at least one replay job")
    if not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("The replay timeout must be finite and positive")
    with tempfile.TemporaryDirectory(prefix="structural-compiler-replay-") as tmp:
        folder = Path(tmp)
        manifest = []
        reports = []
        for i, (source, certificate, query, expected) in enumerate(jobs):
            if type(expected) is not bool:
                raise ValueError("A replay expectation must be boolean")
            row = {"expected": expected}
            hashes = {}
            for role, path in (("source", source), ("certificate", certificate), ("query", query)):
                if path is None and role == "query":
                    continue
                data = Path(path).read_bytes()
                snapshot = folder / f"{i}-{role}.json"
                snapshot.write_bytes(data)
                row[role] = str(snapshot)
                hashes[role + "_sha256"] = hashlib.sha256(data).hexdigest()
            manifest.append(row)
            reports.append(hashes)
        code, transcript = run_manifest(folder, manifest, timeout)
        if code:
            if "invalid compiler input:" in transcript:
                raise Refused("Lean rejected the input grammar:\n" + transcript)
            if len(manifest) == 1 and manifest[0]["expected"]:
                # Opposite verdict on the very same byte snapshots. An unsuccessful
                # positive proof alone would also be consistent with a tooling bug.
                negative = [dict(manifest[0], expected=False)]
                negative_code, negative_transcript = run_manifest(folder, negative, timeout)
                if negative_code == 0:
                    checked_axioms(negative_transcript)
                    raise Refused("Lean proved the submitted source, certificate or query fails its predicate")
            raise RuntimeError("Compiler replay did not finish:\n" + transcript)
    axioms = checked_axioms(transcript)
    return [dict(status="verified" if job[3] else "rejection_verified", axioms=axioms, **hashes)
            for job, hashes in zip(jobs, reports)]


def replay(source, certificate, query=None, *, timeout=REPLAY_TIMEOUT_SECONDS):
    build()
    return replay_batch([(source, certificate, query, True)], timeout=timeout)[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--certificate", type=Path, required=True)
    parser.add_argument("--query", type=Path)
    parser.add_argument("--timeout", type=float, default=REPLAY_TIMEOUT_SECONDS,
                        help="wall-clock seconds per kernel attempt")
    args = parser.parse_args()
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("--timeout must be finite and positive")
    try:
        report = replay(args.source, args.certificate, args.query, timeout=args.timeout)
    except Refused as error:
        print(json.dumps({"status": "refused", "reason": str(error)}), file=sys.stderr)
        return 2
    except Unresolved as error:
        print(json.dumps({"status": "unresolved", "reason": str(error)}), file=sys.stderr)
        return 3
    except (OSError, RuntimeError) as error:
        print(str(error), file=sys.stderr)
        return 1
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
