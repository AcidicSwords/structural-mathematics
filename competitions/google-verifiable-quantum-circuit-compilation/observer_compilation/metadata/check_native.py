"""Compare streaming metadata with the pinned native runtime on actual blocks.

Inputs are canonicalized by native Circuit.to_file before each streaming check.
Actual DQI source windows and complete current chemistry/inverse-square-root
circuits are the substantive checks. Small edge fixtures separately exercise
semantic traps and operation types absent from the actual DQI candidate.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

RUNTIME_SHA = "c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e"
KMX_SHA = "4f5499a873ca89704f6c37b2016ef8786f739e3d9bc04a13f61a27b56c0e0e85"

def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--runtime", type=Path, required=True)
    p.add_argument("--streamer", type=Path, required=True)
    p.add_argument("--candidate-kmx", type=Path, required=True)
    p.add_argument("--chemistry", type=Path, required=True)
    p.add_argument("--invsqrt", type=Path, required=True)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--receipt", type=Path, required=True)
    a = p.parse_args()
    started = time.monotonic()
    assert sha(a.runtime/"kickmix.so")==RUNTIME_SHA
    assert sha(a.candidate_kmx)==KMX_SHA
    a.work.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(a.runtime.resolve()))
    import kickmix
    cases = []
    source_counts = Counter()

    def check(circuit, label, binding, kind):
        canonical = a.work/(label+".kmx")
        circuit.to_file(canonical, format="kmx")
        native = circuit.reaction_depth()
        actual = json.loads(subprocess.check_output([
            str(a.streamer.resolve()), "--canonical-kmx", str(canonical),
            str(circuit.num_qubits), str(circuit.num_bits)], text=True))
        assert actual["reaction_depth"]==native, (label,native,actual)
        assert actual["num_operations"]==len(circuit), (label,"operation count")
        stripped_counts = Counter()
        for key, value in actual["operation_counts"].items():
            stripped_counts[key.removesuffix("_IF")] += value
        native_counts = dict(circuit.operation_statistics())
        # DEBUG_PRINT's native statistic uses the generic name, as does KMX.
        assert dict(stripped_counts)==native_counts, (label,stripped_counts,native_counts)
        if kind=="actual":
            source_counts.update(actual["operation_counts"])
        cases.append({"label": label, "kind":kind, "source":binding,
                      "canonical_kmx_sha256":sha(canonical),
                      "native_reaction_depth":native, "stream_reaction_depth":actual["reaction_depth"],
                      "num_operations":len(circuit), "operation_counts":actual["operation_counts"]})

    size = a.candidate_kmx.stat().st_size
    with a.candidate_kmx.open("rb") as source:
        for index in range(32):
            requested = (size-1)*index//32
            source.seek(requested)
            if requested:
                source.readline()
            start = source.tell()
            lines = [source.readline() for _ in range(32768)]
            end = source.tell()
            text = b"".join(lines)
            check(kickmix.Circuit(text.decode("ascii")), f"dqi_block_{index:02}",
                  {"candidate_kmx_sha256":KMX_SHA, "start_byte":start,
                   "end_byte":end, "source_bytes_sha256":hashlib.sha256(text).hexdigest()},
                  "actual")
    for circuit_path in sorted(a.chemistry.glob("*.kmb")):
        check(kickmix.Circuit.from_file(circuit_path, format="kmb"), circuit_path.stem,
              {"path":str(circuit_path.resolve()),"sha256":sha(circuit_path)}, "actual")
    check(kickmix.Circuit.from_file(a.invsqrt), "invsqrt",
          {"path":str(a.invsqrt.resolve()),"sha256":sha(a.invsqrt)}, "actual")

    edges = {
        "final_reset": "CCZ q0 q1 q2\nR q0\nR q1\nR q2\n",
        "conditional_reset": "CCZ q0 q1 q2\nR q0 if b0\nHMR q0 b1\n",
        "unconditional_reset": "CCZ q0 q1 q2\nR q0\nHMR q0 b1\n",
        "overwritten_measurement": "CCZ q0 q1 q2\nHMR q0 b0\nHMR q3 b0\nR q1\nR q2\n",
        "conditional_measurement": "CCZ q0 q1 q2\nHMR q0 b0\nHMR q3 b0 if b1\nR q1\nR q2\n",
        "overwritten_bit": "HMR q0 b0\nBIT_STORE0 b0\n",
        "conditioned_bit": "HMR q0 b0\nBIT_STORE1 b0 if b1\n",
        "frozen_push": "PUSH_CONDITION if b0\nHMR q0 b0\nX q1\nPOP_CONDITION\nBIT_STORE0 b0\nR q0\n",
        "zero_depth_nested_reset": "CCZ q0 q1 q2\nPUSH_CONDITION if b0\nR q0\nPOP_CONDITION\nHMR q0 b1\n",
        "surplus_pop": "POP_CONDITION\nPOP_CONDITION\nCCX q0 q1 q2\n",
        "near_integer_angle": "Z_POW q0 1.000000000000000000000000000000000001\n",
        "round_to_zero_angle": "Z_POW q0 0.000000000000000000000000000000000000000000001\n",
        "integer_angle": "Z_POW q0 -3.0\nZ_POW q1 2.0 if b0\n",
    }
    for label, text in edges.items():
        check(kickmix.Circuit(text), label, {"input_text":text}, "semantic_edge")
    # All supported nonmetadata types in asymmetric depth states, with and
    # without a local guard, and with a pushed guard. These are breaker tests,
    # not an independent real-world benchmark.
    prefix = "CCX q0 q1 q2\nCCX q2 q3 q4\nHMR q4 b0\nCCZ q3 q5 q6\nHMR q5 b1\n"
    instructions = ["X q2","Z q2","BIT_INVERT b2","BIT_STORE0 b2","BIT_STORE1 b2",
                    "CX q2 q3","CZ q2 q3","SWAP q2 q3","R q3","HMR q3 b2",
                    "CCX q0 q2 q3","CCZ q0 q2 q3","CSWAP q0 q2 q3",
                    "Z_POW q2 0.5","Z_POW q2 1.0","NEG",
                    "DEBUG_PRINT","DEBUG_PRINT q2","DEBUG_PRINT b2"]
    for i, instruction in enumerate(instructions):
        for mode in ("plain", "guarded", "stack"):
            if mode=="plain":
                text = prefix + instruction+"\n"
            elif mode=="guarded":
                text = prefix + instruction+" if b0\n"
            else:
                text = prefix+"PUSH_CONDITION if b0\n"+instruction+" if b1\nPOP_CONDITION\n"
            check(kickmix.Circuit(text), f"operation_{i:02}_{mode}",
                  {"input_text":text}, "semantic_edge")
    result = {"status":"PASS_NATIVE_STREAM_COMPARISONS", "runtime_sha256":RUNTIME_SHA,
              "candidate_canonical_kmx_sha256":KMX_SHA,
              "streamer_binary_sha256":sha(a.streamer),
              "script_sha256":sha(Path(__file__)),
              "num_cases":len(cases), "actual_cases":sum(c["kind"]=="actual" for c in cases),
              "actual_operations_checked":sum(c["num_operations"] for c in cases if c["kind"]=="actual"),
              "actual_operation_coverage":dict(source_counts), "cases":cases,
              "elapsed_seconds":time.monotonic()-started}
    a.receipt.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k!="cases"}), flush=True)

if __name__=="__main__":
    main()

