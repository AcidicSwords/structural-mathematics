"""Read attached notebook JSON; extract evidence without executing cells.

All assignment parsing uses ast.literal_eval on literal dictionaries. Notebook
outputs are recorded evidence supplied with the notebook, not rerun receipts.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
from pathlib import Path
import re

BASE = Path(__file__).resolve().parents[1]
OUT = Path(__file__).resolve().parent
SOURCES = {
    "ozertuu": BASE / "notebooks/google-quantum-ai-vqcc-33-40544-sota-apex.ipynb",
    "konrad": BASE / "notebooks/qcc-best-per-task-merge-lb-33-31051.ipynb",
}


def source(cell):
    value = cell.get("source", [])
    return "".join(value) if isinstance(value, list) else value


def output(cell):
    values = []
    for item in cell.get("outputs", []):
        text = item.get("text", item.get("data", {}).get("text/plain", []))
        values.append("".join(text) if isinstance(text, list) else text)
    return "\n".join(values)


def literal_assignments(text, requested):
    result = {}
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id in requested:
                    result[target.id] = ast.literal_eval(node.value)
    assert set(result) == set(requested)
    return result


def main():
    notebooks, provenance = {}, {}
    for name, path in SOURCES.items():
        raw = path.read_bytes()
        notebooks[name] = json.loads(raw)
        provenance[name] = {"path": str(Path("..") / "notebooks" / path.name), "sha256": hashlib.sha256(raw).hexdigest(),
                            "byte_count": len(raw), "cell_count": len(notebooks[name]["cells"])}
    oz = notebooks["ozertuu"]["cells"]
    ko = notebooks["konrad"]["cells"]
    literals = literal_assignments(source(ko[2]), {"PINS", "CHEM_LOADERS", "REF"})
    pins = {path: {"sha256": row[0], "attribution": row[1], "source_cell": 2}
            for path, row in literals["PINS"].items()}
    for k, digest in literals["CHEM_LOADERS"].items():
        pins[f"dfthcsos/angle_k_{k}.kmb"] = {
            "sha256": digest, "attribution": "goodpjw2008 version-43 loaders on maoxin123 words/layout",
            "source_cell": 2}
    oz_prefix = {}
    for node in ast.parse(source(oz[2])).body:
        if (isinstance(node, ast.Assert) and isinstance(node.test, ast.Compare)
                and isinstance(node.test.left, ast.Subscript)
                and isinstance(node.test.left.value, ast.Name)
                and node.test.left.value.id == "hashes"):
            oz_prefix[ast.literal_eval(node.test.left.slice)] = ast.literal_eval(node.test.comparators[0])
    chem_output = output(oz[3])
    chem = json.JSONDecoder().raw_decode(chem_output[chem_output.index('{'):])[0]
    ko_output = output(ko[2])
    measured = {}
    for task in ("dfthcsos", "invsqrt", "dqi"):
        match = re.search(task + r"\s+PASS cost ([0-9.]+)", ko_output)
        assert match, task
        measured[task] = {"status": "PASS", "score": float(match[1]), "source_cell": 2,
                          "evidence": "attached notebook stdout; not rerun here"}
    measured["dqi"]["value_errors"] = int(re.search(r"value errors ([0-9]+)", ko_output)[1])
    measured["invsqrt"]["worst_error_over_tolerance"] = float(re.search(r"worst ([0-9.]+)", ko_output)[1])
    gm = math.exp(sum(math.log(literals["REF"][task] / measured[task]["score"])
                      for task in literals["REF"]) / 3)
    ko_claimed_lb, oz_claimed_lb = 33.32790, 33.40544
    header_ko_inverse, header_oz_inverse = 60566.56, 60145.77
    header_ko_chemistry = 249036084.01
    inv_gain = header_ko_inverse / header_oz_inverse
    chem_gain = header_ko_chemistry / chem["score"]
    inferred_lb = ko_claimed_lb * (inv_gain * chem_gain) ** (1 / 3)

    restrictions = [
        {"topic": "single-gate edits", "reported": "6187 tested edits failed with an input/record counterexample",
         "does_not_establish": "optimality under multiple coordinated edits, encoding changes, or a different algorithm"},
        {"topic": "187 local phase windows", "reported": "all eight values of the three correction inputs occur; local phase degree three",
         "does_not_establish": "a lower bound for phase descriptions using observations from multiple times or changed arithmetic; future measurement masks cannot be used before they exist"},
        {"topic": "wire liveness and affine ranks", "reported": "sampled DQI peak states have affine rank 901 including the constant column",
         "does_not_establish": "a quantum-memory lower bound; it excludes affine reconstruction through a smaller affine state representation, not arbitrary nonlinear decoding of an injective affine projection"},
        {"topic": "DQI error repair", "reported": "10 of 11 observed failures were zero related; local repair estimates exceed the one-error break-even",
         "does_not_establish": "impossibility of norm-reuse, a different reversible zero chart, or a cheaper globally shared repair"},
        {"topic": "GF arithmetic", "reported": "15/42/99-CCX kernels; no better surveyed construction; a restricted pair-atom lower bound",
         "does_not_establish": "global optimality of the GF(2^12) or GF(2^24) tensor ranks or of task-specific reversible arithmetic"},
        {"topic": "chemistry lambda", "reported": "lambda_eff >46.7861795 from the verifier formula and domain constraints",
         "does_not_establish": "a floor for total chemistry cost when loader gates, width, shape, or representation change"},
        {"topic": "chemistry smaller shapes / brot6", "reported": "best values from bounded multistart optimizations exceed tolerance",
         "does_not_establish": "certified infeasibility or a global optimum"},
        {"topic": "chemistry one-tail cuts", "reported": "GF(2) infeasibility certificates for ten attempts in the fixed version37 bank assignment",
         "does_not_establish": "infeasibility after jointly changing the feature bank, output words, or multiple tails"},
    ]
    report = {
        "status": "READ_ONLY_SOURCE_BOUND_NOTEBOOK_AUDIT",
        "audit_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_notebooks": provenance,
        "notebook_cells_executed": False,
        "official_verifiers_rerun": False,
        "konrad": {
            "claimed_title_score": ko_claimed_lb,
            "original_url_slug_score": 33.31051,
            "pins": pins,
            "reference_costs": literals["REF"],
            "recorded_results": measured,
            "recomputed_default_salt_geometric_mean": gm,
            "wrapper_behavior": "find exact existing assets, assemble 18 members, run all three external official verifiers",
            "new_work_claimed_in_prose": [
                {"topic": "DQI selector", "description": "additive-FFT residuals and six anchors on existing 900Q decoder",
                 "claimed_mean_toffoli_saving_vs_three_anchor": 3.07,
                 "claimed_mean_toffoli_saving_vs_b183c793": 8.8,
                 "generator_in_this_notebook": False},
                {"topic": "chemistry weight refit", "description": "masked projected L-BFGS with zero weights released where KKT conditions fail",
                 "claimed_cost_saving_vs_ebad3710": 94.10, "generator_in_this_notebook": False}],
        },
        "ozertuu": {
            "claimed_title_score": oz_claimed_lb,
            "asserted_hash_prefixes": oz_prefix,
            "hash_assertion_bits": 32,
            "recorded_chemistry_result": chem,
            "wrapper_behavior": "copy existing public-cache assets, assert three hash prefixes, run chemistry verifier, package 18-member portfolio",
            "dqi_verifier_call_present": False,
            "invsqrt_verifier_call_present": False,
            "header_only": {
                "dqi_cost": 305022958244.03, "dqi_mean_toffoli": 316113.35,
                "dqi_qubits": 900, "dqi_phase_errors": 0, "dqi_salts": 5,
                "invsqrt_cost": header_oz_inverse, "invsqrt_qubits": 37,
                "invsqrt_toffoli_equivalent": 1639.42, "invsqrt_shots": 200500000},
            "internal_consistency_notes": [
                "DQI assert/header says 3fb3bafb; credits instead name older 6f292c66",
                "inverse header says Q37 and Teq1639.42, whose product is60658.54, not stated60145.77",
                "no DQI or inverse verifier logs accompany those claims",
                "only table NPZ hash is asserted; the15 chemistry loaders have no independent hash assertions in this wrapper"],
        },
        "portfolio_change_accounting": {
            "assumption": "same DQI artifact/per-salt cost, header inverse costs, and recorded chemistry cost",
            "invsqrt_cost_factor": inv_gain,
            "chemistry_cost_factor": chem_gain,
            "predicted_new_lb_from_old_claim": inferred_lb,
            "new_lb_claim": oz_claimed_lb,
            "invsqrt_share_of_log_cost_gain": math.log(inv_gain) / math.log(inv_gain * chem_gain),
            "chemistry_fixed_resources_max_lambda_reduction_fraction": 1 - 46.7861795 / chem["lambda_eff"],
            "scope": "arithmetic attribution, not an independent leaderboard or circuit verification"
        },
        "negative_result_scope": restrictions,
        "artifact_availability": "notebook source and textual outputs supplied; referenced binary assets are separate and must be acquired and hash-checked before circuit-level claims",
    }
    OUT.joinpath("component_ledger.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "pins": len(pins), "default_salt_gm": gm,
                      "predicted_ozertuu_lb": inferred_lb,
                      "invsqrt_share_of_log_gain": report["portfolio_change_accounting"]["invsqrt_share_of_log_cost_gain"]}, indent=2))


if __name__ == "__main__":
    main()
