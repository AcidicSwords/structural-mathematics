"""Rebuild the current source/endpoint manifest after a completed audit.

This is an indexer, not a proof checker. It refuses a source hash that differs
from the completed full-source receipt. Run verify.py for independent replay.
"""
from pathlib import Path
import hashlib
import json
import re

APP = Path(__file__).resolve().parent
CONTRACTS = {
    "GuardAlgebra": "SAT.09", "GuardSource": "SAT.09",
    "ResourceRemapping": "SAT.10", "ResourceControls": "SAT.10",
    "BinaryImplication": "SAT.11", "BinaryControls": "SAT.11",
    "BinaryAcquisition": "SAT.11", "ContinuationSignatures": "SAT.12",
    "AcquisitionBudget": "SAT.13",
}

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def main():
    receipt = json.loads((APP / "evidence/current/consolidation_receipt.json").read_text())
    assert receipt["status"] == "PASS"
    assert sha(APP / "formal/SATFormal.lean") == receipt["source_sha256"]
    historical = APP / "THEOREM_INDEX_HALL.json"
    assert historical.is_file(), "Preserve the preceding index before rebuilding."
    old = json.loads(historical.read_text())
    assert old["complete_source_sha256"] == receipt["previous_sha256"]
    records = old["records"]
    for record in records:
        record["exact_statement_and_hypotheses"] = (
            "The cited declaration and evidence/hall_checkpoint/signatures.log")
        record["verification_checkpoint"] = "evidence/hall_checkpoint/consolidation_receipt.json"
        assert sha(APP / record["source"]) == record["source_sha256"]
    for row in receipt["new_modules"]:
        path = APP / row["source"]
        assert sha(path) == row["sha256"]
        text = path.read_text()
        starts = [i for i, line in enumerate(text.splitlines(), 1)
                  if re.match(r"^(?:@\[[^]]+\] *)?theorem ([\w.']+)", line)]
        assert len(starts) == len(row["theorems"])
        records.append({
            "contract": CONTRACTS[row["module"]], "module": row["module"],
            "source": row["source"], "source_sha256": row["sha256"],
            "module_import_dependencies": re.findall(r"^import (\S+)$", text, re.M),
            "theorems": [
                {"name": name, "declaration_line": line, "axioms": receipt["axioms"][name]}
                for name, line in zip(row["theorems"], starts)
            ],
            "formal_status": "Fresh standalone and complete-source kernel checks passed",
            "exact_statement_and_hypotheses": "The cited declaration and evidence/current/signatures.log",
            "verification_checkpoint": "evidence/current/consolidation_receipt.json",
        })
    dependencies = dict(old["dependency_graph"])
    dependencies.update({
        "SAT.09": ["SAT.01"], "SAT.10": ["SAT.09"],
        "SAT.11": ["SI.27"], "SAT.12": ["SAT.10"],
        "SAT.13": ["SI.27"],
        "SAT.14": ["SAT.01", "SAT.04", "SAT.08", "SAT.09", "SAT.10", "SAT.11"],
    })
    index = {
        "schema": 2, "source_contracts": "docs/SAT_COMPILER.md (repository root)",
        "written_proofs": "CURRENT_RESEARCH.md",
        "preceding_index": "THEOREM_INDEX_HALL.json",
        "previous_complete_endpoints": receipt["previous_endpoints"],
        "new_endpoint_count": receipt["new_endpoint_count"],
        "complete_endpoint_count": receipt["endpoint_count"],
        "complete_source_sha256": receipt["source_sha256"],
        "axiom_union": receipt["axiom_union"], "records": records,
        "dependency_graph": dependencies,
        "scope": (
            "Exact Lean declarations, hypotheses, source hashes and standard axiom dependencies. "
            "Module imports are a source graph, not all elaborated term references. "
            "SAT.09-11 prove semantic/source acquisition laws. SAT.12 proves the abstract "
            "signature lower bound; the particular occurrence adapter has a written proof "
            "and finite checks. SAT.13 is an exact actual-machine budget equivalence with "
            "P=NP, without a compiler machine realization or universal budget instance. "
            "SAT.14 and the Python runtime have written composition/cost proofs and executable "
            "checks, not kernel verification of the Python interpreter."
        ),
    }
    (APP / "THEOREM_INDEX.json").write_text(json.dumps(index, indent=2) + "\n")
    old_manifest = json.loads((APP / "evidence/hall_checkpoint/source_manifest.json").read_text())
    suites = list(old_manifest["python_suites"])
    suites += [
        "resource_push/test_resource_frontier.py",
        "resource_push/test_binary_source.py",
        "resource_push/resource_experiments.py",
        "resource_push/review_guard_checks.py",
        "resource_push/test_source_binding.py",
    ]
    assert len(suites) == len(set(suites))
    controls = sorted(str(p.relative_to(APP)) for p in (APP / "controls").rglob("*.lean"))
    semantic = json.loads((APP / "evidence/current/semantic_replay.json").read_text())
    assert len(controls) == semantic["control_count"]
    assert semantic["source_sha256"] == receipt["source_sha256"]
    hashes = {}
    for path in sorted(APP.rglob("*")):
        if not path.is_file() or any(part in ("__pycache__", ".lake", ".replay") for part in path.parts):
            continue
        relative = str(path.relative_to(APP))
        if relative in ("MANIFEST.json", ".gitignore") or path.suffix in (".pyc", ".olean", ".ilean"):
            continue
        hashes[relative] = sha(path)
    manifest = {
        "schema": 2, "sha256": hashes, "python_suites": suites,
        "theorem_endpoints": list(receipt["axioms"]), "semantic_controls": controls,
        "scope": "Exact current source/evidence bindings. Digest verification alone is not a fresh execution of each receipt.",
    }
    (APP / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"files": len(hashes), "current_modules": len(receipt["new_modules"]),
                      "indexed_modules_with_prior_checkpoint": len(records),
                      "new_endpoints": receipt["new_endpoint_count"],
                      "complete_endpoints": receipt["endpoint_count"],
                      "controls": len(controls), "python_suites": len(suites)}))

if __name__ == "__main__":
    main()

