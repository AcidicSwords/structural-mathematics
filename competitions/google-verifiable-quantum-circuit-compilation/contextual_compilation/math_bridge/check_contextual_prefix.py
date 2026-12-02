"""Run certified local macro summaries; export real reachable boundary sets.

This prototype stops at the first unsupported boundary and reports PARTIAL,
never promoting a prefix certificate to a whole-circuit result.
"""
from __future__ import annotations
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import time
import numpy as np
import kickmix as km

from check_all_branches import analyze, Refused

ROOT = Path(__file__).resolve().parents[1]
MACRO_SOURCE = ROOT / "invsqrt" / "macro_certificates.py"
PREFIX_SOURCE = Path(__file__).resolve()
BASE_SOURCE = PREFIX_SOURCE.with_name("check_all_branches.py")
spec = importlib.util.spec_from_file_location("checked_local_macros", MACRO_SOURCE)
macros = importlib.util.module_from_spec(spec)
spec.loader.exec_module(macros)


def reachable_codes(qubits, local_qubits, domain):
    length = domain.bit_length()
    codes = np.zeros(length, dtype=np.uint32)
    byte_length = (length + 7) // 8
    for bit, q in enumerate(local_qubits):
        raw = np.frombuffer(qubits[q].to_bytes(byte_length, "little"), dtype=np.uint8)
        column = np.unpackbits(raw, bitorder="little")[:length].astype(np.uint32)
        codes |= column << bit
    active = np.unpackbits(np.frombuffer(domain.to_bytes(byte_length, "little"),
                                        dtype=np.uint8), bitorder="little")[:length].astype(bool)
    return np.unique(codes[active]).tolist(), codes


def run(path: Path, directory: Path) -> dict:
    raw = path.read_bytes()
    sources_before = {source: source.read_bytes()
                      for source in (MACRO_SOURCE, PREFIX_SOURCE, BASE_SOURCE)}
    source_hashes = {"macro_checker_sha256": hashlib.sha256(sources_before[MACRO_SOURCE]).hexdigest(),
                     "prefix_checker_sha256": hashlib.sha256(sources_before[PREFIX_SOURCE]).hexdigest(),
                     "base_checker_sha256": hashlib.sha256(sources_before[BASE_SOURCE]).hexdigest()}
    circuit = km.Circuit.from_file(io.BytesIO(raw))
    text = str(circuit)
    lines = text.splitlines()
    boundaries = {start: (end, guard) for start, end, guard in macros.blocks(lines)}
    directory.mkdir(parents=True, exist_ok=True)
    reports = []
    source_hash = hashlib.sha256(raw).hexdigest()
    started = time.perf_counter()

    def handler(source_lines, start, qubits, domain):
        if start not in boundaries:
            return None
        end, guard = boundaries[start]
        qs = sorted({int(q[1:]) for line in source_lines[start + 1:end]
                     for q in line.split() if q.startswith("q") and q[1:].isdigit()})
        patterns, codes = reachable_codes(qubits, qs, domain)
        zero = [q for q in qs if qubits[q] == 0]
        one = [q for q in qs if qubits[q] == domain]
        record = {"source_circuit_sha256": source_hash,
                  **source_hashes,
                  "source_prefix_sha256": hashlib.sha256("\n".join(source_lines[:start]).encode()).hexdigest(),
                  "start_index": start, "end_index": end, "condition_bit": guard,
                  "local_qubits": qs, "allowed_input_patterns": patterns,
                  "reachable_patterns": len(patterns), "known_zero_qubits": zero,
                  "known_one_qubits": one,
                  "domain": {"minimum": 1, "maximum": 3133452},
                  "scope": "Exact boundary image under the previously certified source prefix; no claim about an unverified suffix."}
        try:
            cert = macros.certify_macro(source_lines, start, end, zero, one,
                                        allowed_input_patterns=patterns)
        except macros.Refused as error:
            record.update({"status": "REFUSED_LOCAL_SUMMARY", "reason": str(error)})
            (directory / f"macro_{start + 1:05d}.json").write_text(json.dumps(record, indent=2) + "\n")
            reports.append(record)
            raise Refused(f"macro at line {start + 1}: {error}") from error
        record.update({"status": "PASS_PREFIX_BOUNDARY", "certificate": cert})
        (directory / f"macro_{start + 1:05d}.json").write_text(json.dumps(record, indent=2) + "\n")
        reports.append(record)
        sign = 0
        # The small actual phase polynomial is evaluated on correlated global
        # wire functions. It is not evaluated on independent guessed inputs.
        for term in cert["phase_ANF"]:
            value = domain
            for bit, q in enumerate(qs):
                if term >> bit & 1:
                    value &= qubits[q]
            sign ^= value
        return cert, sign

    try:
        result = analyze(text, qubit_count=circuit.num_qubits,
                         bit_count=circuit.num_bits,
                         input_qubits=[int(str(q)[1:]) for q in circuit.register_data["x"]],
                         minimum=1, maximum=3133452, checked_macro_handler=handler)
    except Refused as error:
        result = {"status": "PARTIAL_PREFIX_ONLY", "reason": str(error),
                  "whole_circuit_verified": False}
    if path.read_bytes() != raw or any(source.read_bytes() != content
                                      for source, content in sources_before.items()):
        raise Refused("source changed during contextual verification")
    result.update({"source_circuit_sha256": source_hash,
                   **source_hashes,
                   "boundaries_reached": len(reports),
                   "boundaries_certified": sum(r["status"] == "PASS_PREFIX_BOUNDARY" for r in reports),
                   "seconds": time.perf_counter() - started})
    (directory / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    path = ROOT / "invsqrt/reference_sources/nasir26/public_frontier_invsqrt.kmb"
    print(json.dumps(run(path, Path(__file__).parent / "macro_domains"), indent=2))
