#!/usr/bin/env python3
"""Check frozen artifacts and their source/evidence bindings, not official score.

Re-executing mathematical or circuit checks is separate from manifest replay.
--write-manifest is an explicit maintainer operation after reviewing new evidence.
The large, reproducible whole-decoder KMB files are deliberately excluded.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
COMPETITION = HERE.parent
REPO = HERE.parents[2]
MANIFEST = HERE / "ARTIFACTS.json"
OLD_MANIFESTS = {
    "structure_transport": "fa6268d0cf6a59bd176c829ccb9a01adcc43e2a337a9cff4d24ecc3714f4c594",
    "gemini_translation": "fcf0805d4d6398f057774751500a8ebc3843c9268f58d270c80975d80ab475e5",
}


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(name: str) -> dict:
    return json.loads((HERE / name).read_text(encoding="utf-8"))


def bind(path: Path, expected: str) -> None:
    require(path.is_file() and digest(path) == expected, f"Source binding failed: {path}")


def fraction(row: dict) -> Fraction:
    return Fraction(int(row["numerator"]), int(row["denominator"]))


def files() -> dict[str, Path]:
    result = {}
    for path in sorted(HERE.rglob("*")):
        if not path.is_file() or path == MANIFEST:
            continue
        rel = path.relative_to(HERE)
        if "__pycache__" in rel.parts or path.suffix == ".pyc":
            continue
        if str(rel).startswith("dqi/evidence/decoder") and path.suffix == ".kmb":
            continue
        result[rel.as_posix()] = path
    return result


def check_bindings(upstream: Path | None) -> dict:
    retained = 0
    for name, expected in OLD_MANIFESTS.items():
        root = COMPETITION / name
        bind(root / "ARTIFACTS.json", expected)
        previous = json.loads((root / "ARTIFACTS.json").read_text())
        for row in previous["files"]:
            bind(root / row["path"], row["sha256"])
            require((root / row["path"]).stat().st_size == row["bytes"], "Retained size changed")
            retained += 1

    independent = read("independent/phase_adapter_audit.json")
    require(independent["status"] == "PASS_INDEPENDENT_SYMBOLIC_PHASE_ADAPTER_AUDIT", "Independent audit did not pass")
    bind(HERE / "independent/check_phase_adapter.py", independent["script_sha256"])
    require(len(independent["cases"]) == 9 and len(independent["deliberate_corruptions_refused"]) == 5, "Incomplete component audit")
    for name, case in independent["cases"].items():
        bind(HERE / "dqi/evidence" / (name + ".kmx"), case["sha256"])
        require(case["status"] == "PASS" and case["restores_all_inputs_and_cleans_workspace"], "Component contract failed")
        require(case["all_record_polynomial_coefficients_exact"] and case["field_inputs"] == 4096, "Incomplete exact coverage")
    for name, gates, qubits in [("phase32", 32, 33), ("phase62_quantum", 62, 45), ("phase34_public", 34, 33), ("phase64_quantum_public", 64, 45)]:
        case = independent["cases"][name]
        require((case["toffoli_like"], case["qubits"]) == (gates, qubits), "Resource comparison changed")

    v32 = read("dqi/evidence/verification32.json")
    require(v32["status"] == "PASS_EXACT_CONTEXTUAL_32_62_PHASE", "Generator-side phase check failed")
    for path, expected in v32["own_sources_sha256"].items():
        bind(HERE / "dqi" / path, expected)
    for mode in ("baseline", "phase32"):
        build = read(f"dqi/evidence/decoder897_{mode}.build.json")
        bind(HERE / "dqi/integrate_897.py", build["driver_sha256"])
        bind(HERE / "dqi/upstream_binding.json", build["source_binding_sha256"])
        for path, expected in build["adapters_sha256"].items():
            bind(HERE / "dqi" / path, expected)
        require(build["status"] == "SOURCE_BUILT_NOT_OFFICIALLY_VERIFIED" and build["upstream_files_unchanged"], "Build scope or source binding changed")
        require(build["qubits"] == 897 and build["phase_calls"] == {"classical": 38, "with_zero_phase": 36}, "Integration call census changed")
    baseline = read("dqi/evidence/decoder897_baseline.build.json")
    candidate = read("dqi/evidence/decoder897_phase32.build.json")
    require((baseline["toffoli_like_static"], candidate["toffoli_like_static"]) == (454477, 454401), "Full decoder static counts changed")
    integration = read("dqi/evidence/decoder_integration_check.json")
    bind(HERE / "dqi/check_decoder_integration.py", integration["checker_sha256"])
    bind(HERE / "dqi/verify_phase33.py", integration["field_arithmetic_source_sha256"])
    require(integration["status"] == "PASS_SAMPLED_FULL_DECODER_INTEGRATION" and integration["sample_count"] == 4, "Integration evidence failed")
    require(not integration["official_verifier"] and not integration["score_estimate"], "Unsupported integration claim")
    for key, build in (("decoder897_baseline", baseline), ("decoder897_phase32", candidate)):
        row = integration["circuits"][key]
        require(row["sha256"] == build["output_sha256"] and row["phases"] == integration["expected_phases"], "Integration artifact/phase mismatch")
        require(row["input_syndromes_restored"] and row["input_masks_restored"] and row["workspace_clean"], "Integration state contract failed")
    for path, row in read("dqi/evidence/attribution.json")["preserved_files"].items():
        bind(HERE / "dqi" / path, row["sha256"])
    upstream_bound = read("dqi/upstream_binding.json")
    require(upstream_bound["upstream_commit"] == "884620713e9a074503f90b4435500b4d941f7817", "Upstream revision changed")
    if upstream is not None:
        for path, expected in upstream_bound["source_files_sha256"].items():
            bind(upstream / path, expected)

    floor = read("gauge/covariance_floor.json")
    require(floor["status"] == "PASS_EXACT_GLOBAL_COVARIANCE_FLOOR", "Covariance check failed")
    bind(HERE / "gauge/covariance_floor.py", floor["script_sha256"])
    archive = COMPETITION / "structure_transport/reference_inputs/chemistry_source.zip"
    bind(archive, floor["source_archive_sha256"])
    bind(COMPETITION / "gemini_translation/gauge/optimize_copy_gauge.py", floor["source_loader_sha256"])
    require(fraction(floor["normalization"]) - fraction(floor["global_floor"]) == fraction(floor["maximum_possible_reduction"]), "Exact covariance gap mismatch")
    require(fraction(floor["maximum_possible_reduction"]) / fraction(floor["normalization"]) == fraction(floor["maximum_fractional_reduction"]), "Exact fractional bound mismatch")
    require(floor["groups_attaining_global_floor_exactly"] == [2], "Attainment claim changed")

    chemistry = read("chemistry/nonlinear_interfaces.json")
    bind(HERE / "chemistry/audit_nonlinear_interfaces.py", chemistry["script_sha256"])
    require(chemistry["status"] == "PASS_EXACT_SOURCE_BOUND_INTERFACE_AUDIT_NO_NEW_CIRCUIT" and chemistry["priced_gate_improvement"] == 0, "Chemistry audit scope changed")
    with zipfile.ZipFile(archive) as z:
        for path, expected in chemistry["source_bindings"].items():
            matches = [name for name in z.namelist() if Path(name).name == Path(path).name]
            require(len(matches) == 1, f"Ambiguous chemistry source: {path}")
            require(hashlib.sha256(z.read(matches[0])).hexdigest() == expected, f"Chemistry source changed: {path}")
        npz = [name for name in z.namelist() if Path(name).name == "submission.npz"]
        require(len(npz) == 1 and hashlib.sha256(z.read(npz[0])).hexdigest() == floor["source_npz_sha256"], "Covariance NPZ binding failed")

    inverse = read("invsqrt/record_branch.certificate.json")
    bind(COMPETITION / "structure_transport/reference_inputs/invsqrt.kmb", inverse["source_sha256"])
    bind(HERE / "invsqrt/check_record_branch_witnesses.py", inverse["checker_program_sha256"])
    bind(HERE / "invsqrt/record_branch.witnesses.json", inverse["witness_sha256"])
    require(inverse["status"] == "PASS_EXACT_LOCAL_GRAMMAR_OBSTRUCTIONS" and inverse["witness_count"] == 1716, "Incomplete inverse witnesses")
    require(not inverse["new_circuit"] and inverse["priced_gate_improvement"] == 0, "Unsupported inverse improvement")

    formal = read("formal_evidence/result.json")
    ledger = read("formal_contract.json")
    bind(HERE / "check_formal.py", formal["script_sha256"])
    bind(HERE / "formal_evidence/axioms_and_kernel.log", formal["transcript_sha256"])
    for path, expected in formal["bindings"].items():
        bind((REPO if path.startswith("formal/") else HERE) / path, expected)
    bind(HERE / "LatentCompilation.lean", ledger["source_sha256"])
    require(formal["status"] == "PASS_LATENT_COMPILATION_FORMAL" and formal["project_declarations_replayed"] == 13, "Formal replay did not pass")
    require(ledger["theorem_count"] == len(ledger["records"]) == 9, "Formal ledger mismatch")
    require(formal["allowed_axioms"] == ledger["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"], "Axiom scope changed")

    for row in read("chemistry/math_sources.json")["sources"]:
        bind(REPO / row["path"], row["sha256"])
    for row in read("invsqrt/reading_map.json")["entries"]:
        bind(REPO / row["path"], row["sha256"])
    for path, expected in read("dqi/evidence/math_reading_sources.json").items():
        bind(REPO / path, expected)
    return {"prior_bound_files_unchanged": retained, "dqi_components": 9,
            "upstream_files_checked": len(upstream_bound["source_files_sha256"]) if upstream else 0,
            "formal_declarations_replayed_in_retained_receipt": 13,
            "official_verifier": False, "new_leaderboard_score": False}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-manifest", action="store_true")
    parser.add_argument("--upstream-root", type=Path)
    args = parser.parse_args()
    summary = check_bindings(args.upstream_root)
    present = files()
    if args.write_manifest:
        data = {"schema": 1, "scope": "Frozen source, exact component and mathematical evidence; sampled old-decoder integration. No official acceptance or leaderboard claim.",
                "excluded": ["Python bytecode", "regenerable dqi/evidence/decoder*.kmb"],
                "files": [{"path": name, "bytes": path.stat().st_size, "sha256": digest(path)} for name, path in present.items()]}
        MANIFEST.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    data = read("ARTIFACTS.json")
    indexed = {row["path"]: row for row in data["files"]}
    require(set(indexed) == set(present), "Artifact inventory differs from manifest")
    require(len(indexed) == len(data["files"]), "Duplicate manifest path")
    for name, path in present.items():
        bind(path, indexed[name]["sha256"])
        require(path.stat().st_size == indexed[name]["bytes"], f"Artifact size changed: {name}")
    print(json.dumps({"status": "PASS_LATENT_STRUCTURE_PACKAGE", "files": len(indexed), "manifest_sha256": digest(MANIFEST), **summary}, indent=2))


if __name__ == "__main__":
    main()
