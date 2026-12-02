"""Emit unclamped classical coefficient interfaces for independent symbolic replay."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import kickmix as km
import phase32
import phase33


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream-root', type=Path, default=phase33.DEFAULT_UPSTREAM)
    args = parser.parse_args()
    modules = phase33.load_upstream(args.upstream_root)
    out = Path(__file__).resolve().parent/'evidence'
    report = {}
    for zero in (False,True):
        b = km.CircuitBuilder()
        x = b.alloc_qubits(12)
        coefficients = b.alloc_bits(12)
        z = b.alloc_bits(1)[0] if zero else None
        phase32.phase_inverse12(b,x,coefficients,z,modules=modules)
        circuit = b.finish_circuit()
        label = 'phase32_classical_inputs_zero' if zero else 'phase32_classical_inputs'
        text = str(circuit)
        (out/f'{label}.kmx').write_text(text)
        report[label] = {'sha256':hashlib.sha256(text.encode()).hexdigest(),
            'qubits':circuit.num_qubits,'bits':circuit.num_bits,
            'coefficient_classical_inputs':list(range(12)),
            'optional_zero_classical_input':12 if zero else None,
            'input_quantum_wires':list(range(12)),
            'must_restore_classical_inputs':True,
            'toffoli_like':circuit.operation_statistics().num_toffoli_like}
    report['emitter_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    (out/'classical_interfaces.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':main()
