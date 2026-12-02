"""Exact full-domain and all-raw-record replay of the 33/63T adapters.

Integer truth-table lanes cover all 4096 field elements; the quantum mask
case covers all 4096**2 (x,L) basis inputs. Record signs are checked by the
existing independent record-polynomial interpreter. A separate deterministic
Boolean phase interpreter is required and checked against polynomial-basis
field exponentiation (modulus 0x1053), not against the generator's formulas.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import time

import kickmix as km
from phase33 import HERE, build, load_upstream, source_hashes, UPSTREAM_COMMIT, DEFAULT_UPSTREAM

COMPETITION = HERE.parents[1]
CHECKER_DIR = COMPETITION / 'contextual_compilation/math_bridge'
sys.path.insert(0, str(CHECKER_DIR))
from check_all_branches import variable_truth
import check_record_polynomials as records


def mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        if a & 4096:
            a ^= 0x1053
        b >>= 1
    return value


def inverse(a):
    if not a:
        return 0
    value, power = 1, 4094
    while power:
        if power & 1:
            value = mul(value, a)
        a = mul(a, a)
        power >>= 1
    return value


def phase_truth(text, nqubits, nbits, input_width):
    """Exact zero-record phase and trajectories; reject unsupported syntax."""
    n = 1 << input_width
    domain = (1 << n) - 1
    q = [variable_truth(i, n) if i < input_width else 0 for i in range(nqubits)]
    initial = q.copy()
    classical = [0] * nbits
    active, stack, phase = 1, [], 0
    for line in text.splitlines():
        tokens = line.split()
        if not tokens:
            continue
        op, args = tokens[0], tokens[1:]
        if op in {'REGISTER', 'APPEND_TO_REGISTER', 'INFO_TAG'}:
            continue
        condition = 1
        if 'if' in args:
            at = args.index('if')
            assert at == len(args)-2
            condition = classical[int(args[-1][1:])]
            args = args[:at]
        if op == 'PUSH_CONDITION':
            stack.append(active)
            active &= condition
            continue
        if op == 'POP_CONDITION':
            active = stack.pop()
            continue
        if not active * condition:
            continue
        if op.startswith('BIT_'):
            index = int(args[0][1:])
            if op == 'BIT_STORE0': classical[index] = 0
            elif op == 'BIT_STORE1': classical[index] = 1
            elif op == 'BIT_INVERT': classical[index] ^= 1
            else: raise ValueError(op)
            continue
        if op == 'HMR':
            q[int(args[0][1:])] = 0
            classical[int(args[1][1:])] = 0
            continue
        wires = [int(arg[1:]) for arg in args]
        if op == 'X': q[wires[0]] ^= domain
        elif op == 'CX': q[wires[1]] ^= q[wires[0]]
        elif op == 'CCX': q[wires[2]] ^= q[wires[0]] & q[wires[1]]
        elif op == 'SWAP':
            a, b = wires
            q[a], q[b] = q[b], q[a]
        elif op in {'Z', 'CZ', 'CCZ', 'NEG'}:
            value = domain
            for wire in wires: value &= q[wire]
            phase ^= value
        elif op == 'R':
            assert not q[wires[0]], ('dirty reset', line)
        else: raise ValueError((op, args))
    assert not stack
    assert q == initial, 'zero-record data or workspace mismatch'
    return phase


def expected_phase(inverses, *, mask=1, zero=False, quantum=False):
    if not quantum:
        return sum((((value & mask).bit_count() & 1) ^ (zero and x == 0)) << x for x, value in enumerate(inverses))
    expected = 0
    for bit in range(12):
        column = sum(((value >> bit) & 1) << x for x, value in enumerate(inverses))
        period = 4096
        while period < (1 << 24):
            column |= column << period
            period *= 2
        expected ^= column & variable_truth(12+bit, 1 << 24)
    return expected


def check(circuit, expected, *, quantum=False):
    text = str(circuit)
    width = 24 if quantum else 12
    start = time.perf_counter()
    actual = phase_truth(text, circuit.num_qubits, circuit.num_bits, width)
    if actual != expected:
        residual = actual ^ expected
        witness = (residual & -residual).bit_length()-1
        raise AssertionError(('deterministic phase mismatch', witness))
    report = records.analyze(text, qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
        input_qubits=list(range(width)), minimum=0, maximum=(1 << width)-1, max_seconds=120)
    stat = circuit.operation_statistics()
    report.update(circuit_sha256=hashlib.sha256(text.encode()).hexdigest(), deterministic_phase_checked=True,
        deterministic_phase_truth_sha256=hashlib.sha256(expected.to_bytes((1 << width)//8, 'little')).hexdigest(),
        qubits=circuit.num_qubits, bits=circuit.num_bits, toffoli_like=stat.num_toffoli_like,
        complete_check_seconds=time.perf_counter()-start)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=HERE / 'evidence/verification.json')
    parser.add_argument('--upstream-root', type=Path, default=DEFAULT_UPSTREAM)
    args = parser.parse_args()
    modules = load_upstream(args.upstream_root)
    inv = [inverse(x) for x in range(4096)]
    report = {'status': 'PASS_EXACT_33_63_PHASE_ADAPTERS', 'upstream_commit': UPSTREAM_COMMIT,
        'field_modulus': '0x1053', 'zero_convention': 'inv0(0)=0', 'cases': {}}
    for label, options in [('phase33', {}), ('phase33_zero', {'zero': True}), ('phase63_quantum', {'quantum': True})]:
        circuit = build(modules=modules, **options)
        text = str(circuit)
        snapshot = HERE / 'evidence' / f'{label}.kmx'
        assert snapshot.read_text() == text
        result = check(circuit, expected_phase(inv, **options), quantum=options.get('quantum', False))
        report['cases'][label] = result
        print(label, result['toffoli_like'], result['input_count'], result['symbolic_fresh_hmr_variables'], flush=True)

    # Classical coefficient basis and zero coefficient: generator-level coverage
    # plus the full 24-input quantum artifact above establish every coefficient.
    report['classical_coefficient_basis'] = []
    for mask in [0] + [1 << j for j in range(12)]:
        circuit = build(mask=mask, modules=modules)
        result = check(circuit, expected_phase(inv, mask=mask))
        report['classical_coefficient_basis'].append({'mask': mask, 'sha256': result['circuit_sha256'],
            'input_count': result['input_count'], 'all_records': True, 'toffoli_like': result['toffoli_like']})

    # Same-interface public baselines, generated with identical input/mask wiring.
    report['public_baselines'] = {}
    for quantum in (False, True):
        b = km.CircuitBuilder(); x = b.alloc_qubits(12)
        if quantum: L = b.alloc_qubits(12)
        else:
            L = b.alloc_bits(12); b.bit_store(L, False); b.x(L[0])
        modules[1].phase_inverse12_quantum64(b, x, L)
        circuit = b.finish_circuit()
        label = 'phase64_quantum' if quantum else 'phase34'
        (HERE / 'evidence' / f'{label}_public.kmx').write_text(str(circuit))
        report['public_baselines'][label] = check(circuit, expected_phase(inv, quantum=quantum), quantum=quantum)

    # A phase fault must be rejected even when data and all record signs restore.
    circuit = build(modules=modules)
    wrong = str(circuit) + '\nZ q0\n'
    bad = phase_truth(wrong, circuit.num_qubits, circuit.num_bits, 12)
    report['negative_control'] = {'fault': 'append Z q0', 'deterministic_phase_rejected': bad != expected_phase(inv)}
    assert report['negative_control']['deterministic_phase_rejected']
    report['generator_sha256'] = hashlib.sha256((HERE / 'phase33.py').read_bytes()).hexdigest()
    report['verifier_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['checker_sha256'] = hashlib.sha256(records.SOURCE_BYTES).hexdigest()
    report['checker_helper_sha256'] = hashlib.sha256(records.BASE_BYTES).hexdigest()
    report['source_files_sha256'] = source_hashes(modules[0])
    report['not_claimed'] = ['optimality', 'full decoder validity', 'current 900Q submission improvement', 'official score improvement']
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(report['status'])


if __name__ == '__main__':
    main()
