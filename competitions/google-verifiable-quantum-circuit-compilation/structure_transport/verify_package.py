"""Verify immutable files, built components and the historical benchmark link.

This is a provenance/replay gate, not a substitute for semantic proofs or the
organizer verifier. --write-manifest is an explicit maintainer action for a
reviewed new package; normal execution refuses stale or missing evidence.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "ARTIFACTS.json"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def files():
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if path == MANIFEST or "__pycache__" in rel.parts or path.suffix == ".pyc":
            continue
        if rel.parts[0] in {"tmp", ".venv"} or rel.parts[:2] == ("outputs", "dfthcsos"):
            continue
        yield path, rel.as_posix()


def write_manifest():
    manifest = {"schema": 1, "status": "FROZEN_SOURCE_AND_OUTPUT_BINDINGS",
                "scope": "File integrity, not a digital signature, semantic proof or leaderboard acceptance.",
                "excluded": ["ARTIFACTS.json", "__pycache__", "*.pyc", "tmp/", ".venv/", "outputs/dfthcsos/"],
                "files": []}
    for path, rel in files():
        raw = path.read_bytes()
        manifest["files"].append({"path": rel, "bytes": len(raw), "sha256": digest(raw)})
    MANIFEST.write_text(json.dumps(manifest, indent=2) + "\n")


def verify():
    manifest = json.loads(MANIFEST.read_text())
    indexed = {row["path"]: row for row in manifest["files"]}
    present = {rel: path for path, rel in files()}
    if set(indexed) != set(present):
        raise ValueError({"missing": sorted(set(indexed) - set(present)),
                          "unbound": sorted(set(present) - set(indexed))})
    for rel, path in present.items():
        raw = path.read_bytes()
        row = indexed[rel]
        if len(raw) != row["bytes"] or digest(raw) != row["sha256"]:
            raise ValueError(f"Artifact changed: {rel}")
    from build_chemistry import load_sources
    original, _ = load_sources(ROOT / "reference_inputs/chemistry_source.zip",
                               ROOT / "reference_inputs/SOURCE_MANIFEST.json")
    build = json.loads((ROOT / "outputs/build_receipt.json").read_text())
    for rel, expected in build["source_bindings"].items():
        if digest((ROOT / rel).read_bytes()) != expected:
            raise ValueError(f"Builder source changed: {rel}")
    archive_raw = (ROOT / "outputs/chemistry_candidate.zip").read_bytes()
    if digest(archive_raw) != build["candidate_archive_sha256"]:
        raise ValueError("Candidate archive changed")
    with zipfile.ZipFile(io.BytesIO(archive_raw)) as z:
        names = z.namelist()
        expected_names = set(original) | {"LICENSE", "NOTICE.md"}
        if set(names) != expected_names or len(names) != len(expected_names):
            raise ValueError("Candidate archive has unexpected or duplicate members")
        if z.read("dfthcsos/submission.npz") != original["dfthcsos/submission.npz"]:
            raise ValueError("Chemistry parameters changed")
        for row in build["loaders"]:
            name = f"dfthcsos/angle_k_{row['batch']}.kmb"
            if digest(original[name]) != row["source_sha256"] or digest(z.read(name)) != row["candidate_sha256"]:
                raise ValueError(f"Loader identity mismatch: {name}")
            for gate in {"CCX", "CCZ", "CZ", "Z", "HMR"}:
                if row["before"].get(gate, 0) != row["after"].get(gate, 0):
                    raise ValueError(f"Protected gate count changed: {name}, {gate}")
    source_sha = digest((ROOT / "reference_inputs/invsqrt.kmb").read_bytes())
    certificate = json.loads((ROOT / "evidence/invsqrt_full_certificate.json").read_text())
    if certificate["circuit_sha256"] != source_sha or certificate["status"] != "PASS_FULL_DOMAIN_ALL_OUTCOMES":
        raise ValueError("Inverse source certificate mismatch")
    previous = ROOT.parent / "contextual_compilation"
    checks = [(previous / "math_bridge/check_record_polynomials.py", certificate["record_certificate"]["checker_sha256"]),
              (previous / "math_bridge/check_all_branches.py", certificate["record_certificate"]["base_helper_sha256"]),
              (previous / "invsqrt/check_exact_phase.py", certificate["phase_certificate"]["checker_sha256"])]
    for path, expected in checks:
        if digest(path.read_bytes()) != expected:
            raise ValueError(f"Frozen checker changed: {path.name}")
    cleaned = ROOT / "outputs/invsqrt_dead_guard_cleanup.kmb"
    cleanup = json.loads((ROOT / "outputs/invsqrt_dead_guard_cleanup.json").read_text())
    cleaned_sha = digest(cleaned.read_bytes())
    if (cleanup["status"] != "PASS_EXACT_DEAD_GUARD_CLEANUP"
            or cleanup["source_circuit_sha256"] != source_sha
            or cleanup["candidate_sha256"] != cleaned_sha
            or cleanup["certificate"]["circuit_sha256"] != cleaned_sha
            or cleanup["certificate"]["status"] != "PASS_FULL_DOMAIN_ALL_OUTCOMES"
            or cleanup["expected_gate_counts_before"] != cleanup["expected_gate_counts_after"]):
        raise ValueError("Inverse cleanup identity, acceptance or priced-resource comparison mismatch")
    return {"status": "PASS_FROZEN_QUANTUM_RESEARCH_PACKAGE", "files": len(indexed),
            "manifest_sha256": digest(MANIFEST.read_bytes()), "chemistry_assets": len(original),
            "CNOT_removed": build["CNOT_reduction"], "source_inverse_sha256": source_sha,
            "cleaned_inverse_sha256": cleaned_sha,
            "official_verifier": False, "scope": manifest["scope"]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-manifest", action="store_true")
    args = parser.parse_args()
    if args.write_manifest:
        write_manifest()
    print(json.dumps(verify(), indent=2))


if __name__ == "__main__":
    main()
