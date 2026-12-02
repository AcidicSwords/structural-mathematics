"""Compute the required native DQI metadata in isolation with memory checkpoints.

This is a diagnostic and fresh metadata receipt for an interrupted full replay;
it performs no circuit simulation and cannot establish phase/value correctness.
"""
from __future__ import annotations

import argparse
import ctypes
import gc
import importlib.util
import json
from pathlib import Path
import resource
import sys
import time

from rebuild_and_replay import CANDIDATE, COMPETITION, HERE, checked, digest, stamp


def memory():
    values = {}
    for line in Path("/proc/self/status").read_text().splitlines():
        if line.startswith(("VmRSS:", "VmHWM:", "VmSize:")):
            key, value, _ = line.split()
            values[key.rstrip(":") + "_kib"] = int(value)
    values["ru_maxrss_kib"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return values


def trim():
    gc.collect()
    libc = ctypes.CDLL(None)
    if hasattr(libc, "malloc_trim"):
        libc.malloc_trim.argtypes = [ctypes.c_size_t]
        libc.malloc_trim.restype = ctypes.c_int
        return int(libc.malloc_trim(0))
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuit", required=True, type=Path)
    parser.add_argument("--host", required=True, type=Path)
    parser.add_argument("--runtime", required=True, type=Path)
    args = parser.parse_args()
    old = json.loads((COMPETITION / "leaderboard_run/evidence/priced_portfolio_v6.json").read_text())
    checked(args.circuit, CANDIDATE)
    checked(args.host, old["host_verifier_sha256"]["verifiers/dqi/verify_submission_dqi.py"])
    checked(args.runtime / "kickmix.so", old["kickmix_sha256"])
    sys.path.insert(0, str(args.runtime.resolve()))
    import kickmix
    spec = importlib.util.spec_from_file_location("metadata_dqi_host", args.host)
    host = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = host
    spec.loader.exec_module(host)
    started = time.monotonic()
    log_path = HERE / "metadata_progress.jsonl"
    with log_path.open("w", encoding="utf-8", buffering=1) as log:
        def progress(stage, **extra):
            row = {"stage": stage, "at_utc": stamp(), "elapsed_seconds": time.monotonic() - started,
                   "memory": memory(), **extra}
            text = json.dumps(row)
            log.write(text + "\n")
            log.flush()
            print(text, flush=True)

        progress("before_load")
        circuit = kickmix.Circuit.from_file(str(args.circuit))
        progress("after_load")
        canonical_hash = host._circuit_sha256(circuit)
        if canonical_hash != CANDIDATE:
            raise ValueError("Canonical metadata circuit hash mismatch")
        progress("after_canonical_hash", allocator_trim_result=trim())
        stats = dict(circuit.operation_statistics())
        max_toffoli = int(circuit.operation_statistics().num_toffoli_like)
        progress("after_operation_statistics", allocator_trim_result=trim())
        qubits, bits, operations = circuit.num_qubits, circuit.num_bits, len(circuit)
        progress("before_reaction_depth", allocator_trim_result=trim())
        depth = circuit.reaction_depth()
        progress("after_reaction_depth")
    result = {
        "status": "PASS_FRESH_NATIVE_DQI_METADATA", "circuit_sha256": canonical_hash,
        "script_sha256": digest(Path(__file__)),
        "host_verifier_sha256": digest(args.host), "kickmix_sha256": digest(args.runtime / "kickmix.so"),
        "num_qubits": qubits, "num_bits": bits, "num_ops": operations,
        "max_toffoli_count": max_toffoli, "reaction_depth": depth,
        "static_operation_statistics": stats, "progress_sha256": digest(log_path),
        "elapsed_seconds": time.monotonic() - started,
        "scope": "Fresh native metadata only. No sampled shots and no phase/value correctness verdict. Allocator trimming releases unused heap without changing the circuit or host expressions.",
    }
    (HERE / "metadata_receipt.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2), flush=True)


if __name__ == "__main__":
    main()
