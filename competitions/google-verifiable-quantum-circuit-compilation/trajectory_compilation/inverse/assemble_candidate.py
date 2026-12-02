"""Compose disjoint source-bound inverse trajectory replacements and pack zeros."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from trajectory_span import BASELINE, COMPETITION, sha


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, required=True)
    p.add_argument("--manifest", type=Path, action="append", required=True)
    p.add_argument("--work", type=Path, required=True)
    args = p.parse_args()
    if sha(args.source) != BASELINE:
        raise ValueError("Wrong source circuit")
    import kickmix
    c = kickmix.Circuit.from_file(args.source)
    lines = str(c).splitlines()
    blocks, bindings = [], {}
    for path in args.manifest:
        r = json.loads(path.read_text())
        bindings[str(path)] = sha(path)
        if r["source_sha256"] != BASELINE or not r["status"].startswith("PASS_"):
            raise ValueError("Unverified or differently bound replacement")
        if "blocks" in r:
            blocks.extend(r["blocks"])
        else:
            blocks.append({"start": r["start"], "end": r["end"],
                           "original_block_sha256": r["original_block_sha256"],
                           "gates": r["replacement_gates"]})
    blocks.sort(key=lambda r: r["start"])
    output, previous = [], 0
    for r in blocks:
        if r["start"] < previous:
            raise ValueError("Overlapping source replacements")
        original = "\n".join(lines[r["start"]:r["end"]+1]).encode()
        if hashlib.sha256(original).hexdigest() != r["original_block_sha256"]:
            raise ValueError("Block source binding changed")
        output.extend(lines[previous:r["start"]])
        output.extend(r["gates"])
        previous = r["end"] + 1
    output.extend(lines[previous:])
    args.work.mkdir(parents=True, exist_ok=True)
    unpacked = args.work / "composed.kmx"
    unpacked.write_text("\n".join(output) + "\n")
    compiler = COMPETITION / "trajectory_compilation/frames/lifetime_pack.cc"
    compiler_sha = sha(compiler)
    binary = args.work / "lifetime_pack"
    subprocess.run([os.environ.get("CXX", "g++"), "-O3", "-std=c++20", str(compiler), "-o", str(binary)], check=True)
    packed = args.work / "invsqrt.kmx"
    process = subprocess.run([str(binary), str(unpacked), str(packed), "--affine"], check=True, text=True, stdout=subprocess.PIPE)
    statistics = json.loads(process.stdout)
    print(json.dumps({"stage": "packed", **statistics}), flush=True)
    result = kickmix.Circuit.from_file(packed)
    target = args.work / "invsqrt.kmb"
    result.to_file(target, format="kmb")
    import certify_invsqrt
    certificate = certify_invsqrt.certify(target)
    from exact_record_gate_cost import count
    cost = count(target)
    if sha(compiler) != compiler_sha:
        raise ValueError("Packing compiler changed during execution")
    for path, digest in bindings.items():
        if sha(path) != digest:
            raise ValueError("Replacement receipt changed during execution")
    report = {"status": "PASS_COMPOSED_FULL_DOMAIN_ALL_RECORDS", "source_sha256": BASELINE,
              "candidate_sha256": sha(target), "qubits": result.num_qubits,
              "replacement_regions": len(blocks), "manifest_bindings": bindings,
              "assembler_sha256": sha(__file__), "packing_source_sha256": compiler_sha,
              "packing_binary_sha256": sha(binary), "packing_statistics": statistics,
              "composite_certificate": certificate, "exact_expected_cost": cost,
              "scope": "Complete ideal-gate correctness and exact expected gate counts. Official native pricing is a separate required gate."}
    (args.work / "candidate_receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "qubits": result.num_qubits,
                      "candidate_sha256": report["candidate_sha256"], "expected": cost["expected"]}), flush=True)


if __name__ == "__main__":
    main()
