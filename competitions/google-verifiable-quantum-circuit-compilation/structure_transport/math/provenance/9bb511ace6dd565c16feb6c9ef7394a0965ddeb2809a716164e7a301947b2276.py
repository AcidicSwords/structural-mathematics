"""Audit temporal gradients on actual current-circuit states and every record.

This is a sampled-input semantic regression, not a contest-wide proof or a
constructed benchmark. It tests the proposal tracer against the exact Boolean
gradient identity at each eligible CCX in the acquired source.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import random

import kickmix as km
import record_trace


HERE = Path(__file__).resolve().parent


def audit(path):
    raw = path.read_bytes()
    source = Path(__file__).read_bytes()
    circuit = km.Circuit.from_file(io.BytesIO(raw))
    values = list(range(1, 257)) + random.Random(361609).sample(range(257, 3133453), 2048)
    engine = record_trace.load_checker().Engine((1 << len(values)) - 1)
    prior = None
    gates = checks = phase_snapshots = 0

    def tap(state):
        nonlocal prior, gates, checks, phase_snapshots
        if state.phase is not None:
            phase_snapshots += 1
        if prior is not None and state.start_index == prior.start_index + 1:
            tokens = prior.line.split()
            if (len(tokens) == 4 and tokens[0] == "CCX" and
                    prior.active == frozenset({0})):
                a, b, target = [int(q[1:]) for q in tokens[1:]]
                product = engine.qmul(prior.quantum[a], prior.quantum[b])
                assert engine.qxor(prior.quantum[target], state.quantum[target]) == product
                for probe in range(circuit.num_qubits):
                    if probe == target:
                        continue
                    assert prior.quantum[probe] == state.quantum[probe]
                    before = engine.qmul(prior.quantum[target], prior.quantum[probe])
                    after = engine.qmul(state.quantum[target], state.quantum[probe])
                    expected = engine.qmul(product, prior.quantum[probe])
                    assert engine.qxor(before, after) == expected
                    checks += 1
                gates += 1
        prior = state

    trace = record_trace.trace_program(str(circuit), qubit_count=circuit.num_qubits,
        bit_count=circuit.num_bits, input_qubits=list(range(22)), input_values=values,
        on_cut=tap, include_phase=True)
    if path.read_bytes() != raw or Path(__file__).read_bytes() != source:
        raise RuntimeError("source changed during actual-state audit")
    return {"status": "PASS_ACTUAL_SOURCE_GRADIENT_AUDIT",
        "source_circuit_sha256": hashlib.sha256(raw).hexdigest(),
        "test_source_sha256": hashlib.sha256(source).hexdigest(),
        "unconditional_ccx_updates_checked": gates,
        "quadratic_potential_gradient_equalities": checks,
        "record_phase_snapshots": phase_snapshots,
        "trace": trace,
        "full_domain_claim": False,
        "scope": "Exact identities on actual sampled-input states with all formal measurement outcomes; no candidate optimization or official score claim."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuit", type=Path,
        default=HERE.parent / "phase/public_cache/invsqrt.kmb")
    parser.add_argument("--output", type=Path, default=HERE / "transport_actual_audit.json")
    args = parser.parse_args()
    result = audit(args.circuit)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
