#!/usr/bin/env python3
"""Check the frozen proposal-translation package and its actual source bindings.

This verifies artifact integrity and provenance. Replaying the component
checkers is a separate operation; neither action is an official Kaggle check.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import zipfile


ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "ARTIFACTS.json"
TRANSPORT = ROOT.parent / "structure_transport"
CONTEXT = ROOT.parent / "contextual_compilation"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def json_file(name: str) -> dict:
    return json.loads((ROOT / name).read_text())


def artifacts():
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file() or path == MANIFEST:
            continue
        rel = path.relative_to(ROOT)
        if set(rel.parts) & {"__pycache__", "tmp", "scratch"} or path.suffix == ".pyc":
            continue
        yield rel.as_posix(), path


def bind(value: str, path: Path) -> None:
    if value != digest(path):
        raise ValueError(f"Source binding mismatch: {path}")


def check_bindings() -> None:
    source_inverse = TRANSPORT / "reference_inputs/invsqrt.kmb"
    source_chemistry = TRANSPORT / "reference_inputs/chemistry_source.zip"
    with zipfile.ZipFile(source_chemistry) as archive:
        npz_sha = hashlib.sha256(archive.read("dfthcsos/submission.npz")).hexdigest()
    if npz_sha != "33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec":
        raise ValueError("Current chemistry source NPZ changed")
    inv = json_file("invsqrt/rotation_obstructions.json")
    bind(inv["source_sha256"], source_inverse)
    bind(inv["checker_sha256"], ROOT / "invsqrt/certify_rotation_obstructions.py")
    bind(inv["witness_sha256"], ROOT / "invsqrt/rotation_witnesses.json")
    bind(inv["frozen_evaluator_sha256"], CONTEXT / "invsqrt/check_exact_phase.py")
    if inv["status"] != "PASS_ALL_33_ROTATION_OBSTRUCTIONS" or inv["rotation_count"] != 33:
        raise ValueError("Inverse obstruction receipt is incomplete")
    independent = json_file("invsqrt/independent_rotation_audit.json")
    for key, path in {
        "circuit": source_inverse,
        "witnesses": ROOT / "invsqrt/rotation_witnesses.json",
        "certificate": ROOT / "invsqrt/rotation_obstructions.json",
        "certificate_checker": ROOT / "invsqrt/certify_rotation_obstructions.py",
        "independent_checker": ROOT / "invsqrt/independent_rotation_audit.py",
    }.items():
        bind(independent["bindings_sha256"][key], path)
    if independent["status"] != "PASS_INDEPENDENT_SCALAR_REPLAY_AND_INTERVAL_CHECK":
        raise ValueError("Independent inverse replay did not pass")

    bindings = [
        ("invsqrt/claim_corrections.json", "script_sha256", "invsqrt/audit_claims.py"),
        ("dqi/tower_audit.json", "script_sha256", "dqi/audit_tower.py"),
        ("dqi/nonlinear_deletion_screen.json", "script_sha256", "dqi/scan_nonlinear_deletion.py"),
        ("dqi/nonlinear_deletion_screen.json", "arithmetic_reference_sha256", "dqi/audit_tower.py"),
        ("gauge/evidence/search.json", "script_sha256", "gauge/optimize_copy_gauge.py"),
        ("gauge/evidence/exact_pair_certificate.json", "script_sha256", "gauge/certify_pair_gauge.py"),
        ("gauge/evidence/exact_pair_certificate.json", "source_loader_sha256", "gauge/optimize_copy_gauge.py"),
        ("gauge/evidence/independent_audit.json", "audit_sha256", "gauge/audit_pair_certificate.py"),
        ("gauge/evidence/independent_audit.json", "retained_certificate_sha256", "gauge/evidence/exact_pair_certificate.json"),
        ("chemistry/real_factorization_audit.json", "script_sha256", "chemistry/audit_real_factorization.py"),
        ("chemistry/real_factorization_audit.json", "covariance_certificate_sha256", "chemistry/covariance_certificate.py"),
        ("chemistry/loader_context_audit.json", "script_sha256", "chemistry/audit_loader_context.py"),
    ]
    for report, key, source in bindings:
        bind(json_file(report)[key], ROOT / source)
    for path in sorted((ROOT / "invsqrt").glob("refit_*.json")):
        report = json.loads(path.read_text())
        bind(report["source_sha256"], source_inverse)
        bind(report["script_sha256"], ROOT / "invsqrt/phase_refit.py")
    dqi = json_file("dqi/nonlinear_deletion_screen.json")
    bind(dqi["source_circuit_sha256"], TRANSPORT / "portfolio/dqi_inverse_phase34.kmx")
    if dqi["deletions_tested"] != 34 or any(row["target_in_span"] for row in dqi["trials"]):
        raise ValueError("DQI deletion scope differs from the frozen no-fit result")
    for name, key in [
        ("gauge/evidence/search.json", "source_sha256"),
        ("gauge/evidence/exact_pair_certificate.json", "source_sha256"),
        ("chemistry/real_factorization_audit.json", "source_npz_sha256"),
        ("chemistry/loader_context_audit.json", "source_npz_sha256"),
    ]:
        if json_file(name)[key] != npz_sha:
            raise ValueError(f"Chemistry source differs: {name}")
    bind(json_file("chemistry/loader_context_audit.json")["source_archive_sha256"], source_chemistry)
    if json_file("gauge/evidence/exact_pair_certificate.json")["pairs"] != 9315:
        raise ValueError("Incomplete pair-gauge certificate")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-manifest", action="store_true",
                        help="Explicitly freeze a newly reviewed package; normal verification never rewrites it.")
    args = parser.parse_args()
    check_bindings()
    present = dict(artifacts())
    if args.write_manifest:
        data = {"schema": 1,
                "scope": "Source and evidence integrity; not semantic proof, digital signature or official acceptance.",
                "excluded": ["ARTIFACTS.json", "**/__pycache__/**", "**/tmp/**", "**/scratch/**", "*.pyc"],
                "files": [{"path": name, "bytes": path.stat().st_size, "sha256": digest(path)}
                          for name, path in present.items()]}
        MANIFEST.write_text(json.dumps(data, indent=2) + "\n")
    data = json.loads(MANIFEST.read_text())
    expected = {row["path"]: row for row in data["files"]}
    if set(expected) != set(present):
        raise ValueError({"missing": sorted(set(expected) - set(present)),
                          "unbound": sorted(set(present) - set(expected))})
    for name, path in present.items():
        if expected[name]["sha256"] != digest(path) or expected[name]["bytes"] != path.stat().st_size:
            raise ValueError(f"Artifact changed: {name}")
    print(json.dumps({"status": "PASS_GEMINI_TRANSLATION_PACKAGE",
                      "files": len(expected), "manifest_sha256": digest(MANIFEST),
                      "source_bindings_checked": True, "official_verifier_ran": False,
                      "score_improvement_claimed": False}, indent=2))


if __name__ == "__main__":
    main()
