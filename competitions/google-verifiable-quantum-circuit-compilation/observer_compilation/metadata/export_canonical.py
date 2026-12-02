"""Export the actual rebuilt DQI KMB through the hash-pinned official runtime."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import resource
import sys
import time

CIRCUIT_SHA = "aa5449df512d0577e1fe4e082655ed2ad73c33b60f5565c2424f0d13b557d89d"
RUNTIME_SHA = "c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e"

def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--circuit", required=True, type=Path)
    p.add_argument("--runtime", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    p.add_argument("--receipt", required=True, type=Path)
    a = p.parse_args()
    started = time.monotonic()
    assert sha(a.circuit) == CIRCUIT_SHA, "Unrecognized candidate KMB"
    assert sha(a.runtime / "kickmix.so") == RUNTIME_SHA, "Unrecognized official runtime"
    sys.path.insert(0, str(a.runtime.resolve()))
    import kickmix
    c = kickmix.Circuit.from_file(a.circuit, format="kmb")
    print(json.dumps({"stage": "loaded", "operations": len(c), "num_qubits": c.num_qubits,
                      "num_bits": c.num_bits}), flush=True)
    c.to_file(a.output, format="kmx")
    result = {"status": "EXPORTED_FRESH_CANONICAL_KMX", "circuit_path": str(a.circuit.resolve()),
              "circuit_sha256": CIRCUIT_SHA, "runtime_sha256": RUNTIME_SHA,
              "canonical_kmx_path": str(a.output.resolve()), "canonical_kmx_sha256": sha(a.output),
              "canonical_kmx_bytes": a.output.stat().st_size, "num_operations": len(c),
              "num_qubits": c.num_qubits, "num_bits": c.num_bits,
              "operation_statistics": dict(c.operation_statistics()),
              "script_sha256": sha(Path(__file__)), "elapsed_seconds": time.monotonic()-started,
              "max_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    a.receipt.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result), flush=True)

if __name__ == "__main__":
    main()
