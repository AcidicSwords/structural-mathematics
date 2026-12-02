"""Compose two independently implemented checks on identical circuit bytes.

The symbolic record checker proves input restoration, clean workspace and
outcome-independent phase. The fixed-record checker proves the actual required
phase interval over the same complete input domain using integer arithmetic.
Their conjunction covers every input and padded measurement record.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parent
SOURCE_BYTES = Path(__file__).read_bytes()
sys.path[:0] = [str(ROOT / "math_bridge"), str(ROOT / "invsqrt")]
import check_record_polynomials as records
import check_exact_phase as accuracy


def certify(path):
    started = time.perf_counter()
    raw = Path(path).read_bytes()
    record_report = records.check_file(path)
    phase_report = accuracy.check_file(path)
    for key in ("circuit_sha256", "canonical_text_sha256", "minimum_x", "maximum_x",
                "input_count", "kickmix_version", "kickmix_module_sha256"):
        if record_report[key] != phase_report[key]:
            raise ValueError(f"mismatched verification contracts: {key}")
    if (not record_report["measurement_outcomes_exhaustive"]
            or not record_report["domain_exhaustive"]
            or not phase_report["domain_exhaustive"]):
        raise ValueError("incomplete verification contract")
    digest = hashlib.sha256(raw).hexdigest()
    if digest != record_report["circuit_sha256"] or Path(path).read_bytes() != raw:
        raise ValueError("circuit changed during composite verification")
    if Path(__file__).read_bytes() != SOURCE_BYTES:
        raise ValueError("composite checker source changed during verification")
    return {"status": "PASS_FULL_DOMAIN_ALL_OUTCOMES", "official_verifier": False,
            "circuit_sha256": digest, "input_count": record_report["input_count"],
            "measurement_records": record_report["record_space"],
            "input_restored": True, "scratch_clean": True,
            "phase_accuracy_arithmetic": "exact integer inequalities",
            "outcome_independence_arithmetic": "exact Boolean and Z/8 polynomials",
            "record_certificate": record_report, "phase_certificate": phase_report,
            "composite_checker_sha256": hashlib.sha256(SOURCE_BYTES).hexdigest(),
            "seconds": time.perf_counter() - started,
            "scope": "Complete stated invsqrt input domain and every padded raw HMR record; exact ideal-gate semantics and required approximation tolerance. The coherent-channel conclusion follows from the stated Kraus theorem, subject to these Python implementations and the pinned parser trust base. No fresh Lean proof, synthesized-gate error budget, official acceptance or official score is asserted."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("circuit", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    protected = [args.circuit, Path(__file__), records.SOURCE_PATH,
                 records.BASE_PATH, accuracy.SOURCE_PATH]
    for path in protected:
        if args.output.resolve() == path.resolve() or (args.output.exists() and args.output.samefile(path)):
            parser.error("output aliases a protected source")
    result = certify(args.circuit)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ("status", "input_count", "measurement_records", "seconds")}, indent=2))
