"""Bind fresh streaming depth, native cross-checks and primary-source review.

This does not simulate the full DQI verifier, and never reads a prior depth.
The independent full-shot host replay owns the phase/value verdict.
"""
from __future__ import annotations
import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
COMMIT = "f559b12af459e7e97e6c6c382434431c03b903c9"
CIRCUIT = "aa5449df512d0577e1fe4e082655ed2ad73c33b60f5565c2424f0d13b557d89d"
RUNTIME = "c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e"

def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--streamer", type=Path, required=True)
    p.add_argument("--runtime", type=Path, required=True)
    a = p.parse_args()
    export = json.loads((HERE/"canonical_export.json").read_text())
    stream = json.loads((HERE/"full_stream_result.json").read_text())
    comparison = json.loads((HERE/"native_comparison.json").read_text())
    assert export["circuit_sha256"] == CIRCUIT
    assert sha(export["circuit_path"]) == CIRCUIT
    assert sha(export["canonical_kmx_path"]) == export["canonical_kmx_sha256"]
    assert sha(a.runtime/"kickmix.so") == RUNTIME == comparison["runtime_sha256"]
    assert export["canonical_kmx_sha256"] == comparison["candidate_canonical_kmx_sha256"]
    assert comparison["status"] == "PASS_NATIVE_STREAM_COMPARISONS"
    assert sha(a.streamer) == comparison["streamer_binary_sha256"]
    assert sha(HERE/"check_native.py") == comparison["script_sha256"]
    assert sha(HERE/"export_canonical.py") == export["script_sha256"]
    for key in ("num_operations", "num_qubits", "num_bits"):
        assert stream[key] == export[key], key
    counts = Counter()
    for key, value in stream["operation_counts"].items():
        counts[key.removesuffix("_IF")] += value
    assert dict(counts) == export["operation_statistics"], "Full native inventory mismatch"
    review_path = HERE/"independent_review.md"
    review = review_path.read_text()
    implementation = HERE/"reaction_depth_stream.cc"
    assert sha(implementation) in review, "Review must bind final source"
    assert sha(a.streamer) in review, "Review must bind checked binary"
    assert "No remaining blocker" in review, "Missing independent review verdict"
    local_sources = {str(f.relative_to(HERE)):sha(f)
                     for f in sorted((HERE/"upstream").iterdir())}
    local_sources.update({name:sha(HERE/name) for name in (
        "reaction_depth_stream.cc", "export_canonical.py", "check_native.py",
        "finalize_receipt.py", "independent_review.md")})
    result = {
        "status":"verified",
        "created_at_utc":datetime.now(timezone.utc).isoformat(),
        "circuit_sha256":CIRCUIT,
        "reaction_depth":stream["reaction_depth"],
        "canonical_kmx_sha256":export["canonical_kmx_sha256"],
        "num_operations":stream["num_operations"],
        "num_qubits":stream["num_qubits"],
        "num_bits":stream["num_bits"],
        "runtime_sha256":RUNTIME,
        "streamer_binary_sha256":sha(a.streamer),
        "implementation_sha256":sha(implementation),
        "upstream_commit":COMMIT,
        "upstream_recurrence_url":f"https://github.com/quantumlib/Qualtran/blob/{COMMIT}/kickmix/src/kickmix/circuit/circuit_util.cc",
        "upstream_materialization_url":f"https://github.com/quantumlib/Qualtran/blob/{COMMIT}/kickmix/src/kickmix/circuit/circuit.cc",
        "known_upstream_issue":"https://github.com/quantumlib/Qualtran/issues/1993",
        "known_upstream_streaming_pr":"https://github.com/quantumlib/Qualtran/pull/1994",
        "compiler":subprocess.check_output(["g++","--version"],text=True).splitlines()[0],
        "compile_flags":["-O3","-std=c++20","-Wall","-Wextra","-Wpedantic"],
        "streaming_measurement":stream,
        "native_comparisons":{
            "num_cases":comparison["num_cases"],
            "actual_cases":comparison["actual_cases"],
            "actual_operations_checked":comparison["actual_operations_checked"],
            "actual_operation_coverage":comparison["actual_operation_coverage"]},
        "source_sha256":local_sources,
        "evidence_sha256":{name:sha(HERE/name) for name in (
            "canonical_export.json","full_stream_result.json","native_comparison.json")},
        "scope":"Exact upstream reaction-depth recurrence evaluated freshly on all operations of this hash-bound candidate. Canonical native KMX input is required. Independent source induction and native bounded comparisons support port equivalence. This is metadata verification only; full host phase/value tests are recorded separately.",
        "host_integration":"The host may replace only Circuit.reaction_depth for the exact bound candidate, using this freshly computed value. This must be disclosed as a transparent memory workaround. It does not alter circuit operations, shot inputs, seeds, predicates, operation statistics or pricing expressions.",
        "novelty":"Known upstream memory issue and known streaming remedy; no new metric or novel algorithm claimed.",
        "historical_depth_used_as_input":False,
    }
    target = HERE/"reaction_depth_receipt.json"
    temporary = target.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(result, indent=2)+"\n")
    temporary.replace(target)
    print(json.dumps({"status":result["status"],"reaction_depth":result["reaction_depth"],
                      "receipt":str(target),"receipt_sha256":sha(target)}),flush=True)

if __name__=="__main__":
    main()

