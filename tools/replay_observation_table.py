"""Replay one actual source, certificate and finite observation table in Lean.

The generated frontend imports the opt-in runtime theorem, then concatenates the
unchanged source parser and a table-only suffix.  All three inputs are opened by
Lean from immutable snapshots.  Python never re-encodes their mathematical data.
"""

import argparse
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
sys.path.insert(0, str(ROOT))

from src.observation_compiler import Refused, Unresolved
from tools import replay_compiler as original

FORMAL = ROOT / "formal"
MODULE = "SpectralCertificates.Runtime.ObservationTable"
SUFFIX = FORMAL / "ReplayObservationTableSuffix.lean"
TABLE_THEOREM = "SpectralCertificates.CompilerFrontend.table_replayed"


def _table_axioms(transcript):
    match = re.search(r"'" + re.escape(TABLE_THEOREM)
                      + r"' depends on axioms:\s*\[([^\]]*)\]", transcript)
    if match is None:
        raise RuntimeError("Missing kernel axiom report for the applied observation table result")
    axioms = sorted(name.strip() for name in match[1].split(",") if name.strip())
    if set(axioms) - original.PERMITTED:
        raise RuntimeError(f"Unexpected axioms on observation table replay: {axioms}")
    return axioms


def _audit(transcript):
    model_axioms = original.checked_axioms(transcript)
    table_axioms = _table_axioms(transcript)
    return {"axioms": sorted(set(model_axioms) | set(table_axioms)),
            "model_axioms": model_axioms, "table_axioms": table_axioms}


def _build():
    proc = subprocess.run(["lake", "build", MODULE], cwd=FORMAL,
                          capture_output=True, encoding="utf-8")
    if proc.returncode:
        raise RuntimeError("Observation table replay module failed to build:\n"
                           + proc.stdout + proc.stderr)


def _run(folder, manifest, generated, table, expected, timeout):
    manifest_path = folder / "manifest.json"
    manifest_path.write_text(json.dumps(manifest, ensure_ascii=True), encoding="utf-8")
    paths = original.lean_environment()
    env = dict(os.environ, **paths,
               STRUCTURAL_COMPILER_REPLAY_INPUTS=str(manifest_path),
               STRUCTURAL_OBSERVATION_TABLE_INPUT=str(table),
               STRUCTURAL_OBSERVATION_TABLE_EXPECTED="true" if expected else "false")
    try:
        proc = subprocess.run([paths["LEAN"], str(generated)], cwd=FORMAL, env=env,
                              capture_output=True, encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired as error:
        raise Unresolved(f"Lean exceeded the {timeout}-second observation table replay allowance") from error
    transcript = proc.stdout + proc.stderr
    if proc.returncode and any(token in transcript.lower() for token in (
        "out of memory", "maximum number of heartbeats", "maximum recursion depth",
        "stack overflow", "deterministic) timeout",
    )):
        raise Unresolved("Lean exceeded its observation table checking resources:\n" + transcript)
    return proc.returncode, transcript


def replay_table(source_path, certificate_path, table_path, *, timeout=180, expected=True):
    """Check a positive table, or explicitly prove its negative finite predicate.

    Source and certificate admission is positive in both modes.  A successful
    negative request reports rejection_verified.  Failure of a positive table
    is called Refused only after a grammar refusal or a successful opposite
    kernel verdict; an unexplained proof failure remains RuntimeError.
    """
    if not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("The replay timeout must be finite and positive")
    if type(expected) is not bool:
        raise ValueError("A replay expectation must be boolean")
    _build()
    with tempfile.TemporaryDirectory(prefix="structural-table-replay-") as tmp:
        folder = Path(tmp)
        snapshots = {}
        hashes = {}
        for role, path in (("source", source_path), ("certificate", certificate_path), ("table", table_path)):
            data = Path(path).read_bytes()
            snapshot = folder / (role + ".json")
            snapshot.write_bytes(data)
            snapshots[role] = snapshot
            hashes[role + "_sha256"] = hashlib.sha256(data).hexdigest()
        generated = folder / "ReplayObservationTable.lean"
        generated.write_bytes(("import " + MODULE + "\n").encode("utf-8")
                              + (FORMAL / "ReplayCompiler.lean").read_bytes()
                              + b"\n" + SUFFIX.read_bytes())
        manifest = [{"source": str(snapshots["source"]),
                     "certificate": str(snapshots["certificate"]), "expected": True}]
        code, transcript = _run(folder, manifest, generated, snapshots["table"], expected, timeout)
        if code:
            if "invalid compiler input:" in transcript or "invalid observation table input:" in transcript:
                raise Refused("Lean rejected the source, certificate or table grammar:\n" + transcript)
            if expected:
                negative_code, negative_transcript = _run(
                    folder, manifest, generated, snapshots["table"], False, timeout)
                if negative_code == 0:
                    _audit(negative_transcript)
                    raise Refused("Lean proved the submitted observation table fails TableOK")
                # A false source-certificate premise also prevents both table
                # proofs.  Ask the original checker for its opposite verdict on
                # these same snapshots, rather than misclassifying a tool error.
                try:
                    source_code, source_transcript = original.run_manifest(
                        folder, [dict(manifest[0], expected=False)], timeout)
                except original.Unresolved as error:
                    raise Unresolved(str(error)) from error
                if source_code == 0:
                    original.checked_axioms(source_transcript)
                    raise Refused("Lean proved the submitted source or certificate fails its predicate")
            raise RuntimeError("Observation table replay did not finish:\n" + transcript)
        audits = _audit(transcript)
        return {"status": "verified" if expected else "rejection_verified", **hashes, **audits}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--certificate", type=Path, required=True)
    parser.add_argument("--table", type=Path, required=True)
    parser.add_argument("--timeout", type=float, default=180)
    args = parser.parse_args()
    try:
        report = replay_table(args.source, args.certificate, args.table, timeout=args.timeout)
    except Unresolved as error:
        print(json.dumps({"status": "unresolved", "reason": str(error)}), file=sys.stderr)
        return 3
    except (ValueError, OSError) as error:
        print(json.dumps({"status": "refused", "reason": str(error)}), file=sys.stderr)
        return 2
    except RuntimeError as error:
        print(json.dumps({"status": "error", "reason": str(error)}), file=sys.stderr)
        return 1
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
