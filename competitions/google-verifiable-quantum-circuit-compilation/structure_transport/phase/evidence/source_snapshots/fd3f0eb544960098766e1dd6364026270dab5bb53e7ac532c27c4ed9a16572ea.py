"""Extract quantum controls that are classical on the actual active domain.

Sampled all-record traces propose expressions in currently live classical
bits. Every accepted replacement must pass the unchanged complete-domain,
all-record, exact-phase composite verifier. Rejected bytes are reproducible
from the saved source-bound patches and are not retained in bulk.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import io
import json
from pathlib import Path
import random
import re
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE.parent / 'math'), str(ROOT / 'quantum-research')]
from record_trace import trace_program, load_checker
import certify_invsqrt


def solve_live(target, condition, classical, engine):
    if not target:
        return 0
    if target == condition:
        return 1 << len(classical)
    for i, value in enumerate(classical):
        if engine.cmul(condition, value) == target:
            return 1 << i
    basis = {}
    for i, source in [(len(classical), frozenset({0}))] + list(enumerate(classical)):
        value = engine.cmul(condition, source)
        combination = 1 << i
        while value:
            pivot = max(value)
            if pivot not in basis:
                basis[pivot] = (value, combination)
                break
            old, indices = basis[pivot]
            value ^= old
            combination ^= indices
    value, combination = target, 0
    while value:
        pivot = max(value)
        if pivot not in basis:
            return None
        old, indices = basis[pivot]
        value ^= old
        combination ^= indices
    return combination


def propose(path, values):
    import kickmix as km
    raw = path.read_bytes()
    circuit = km.Circuit.from_file(io.BytesIO(raw))
    text = str(circuit)
    engine = load_checker().Engine((1 << len(values)) - 1)
    hits, census = [], Counter()

    def tap(state):
        tokens = state.line.split()
        if not tokens or tokens[0] not in {'CCX', 'CCZ', 'CSWAP'}:
            return
        op, args = tokens[0], tokens[1:]
        condition, local_bit = state.active, None
        if 'if' in args:
            local_bit = int(args[-1][1:])
            condition = engine.cmul(condition, state.classical[local_bit])
            args = args[:-2]
        census['paid_gates'] += 1
        controls = [0, 1] if op == 'CCX' else [0, 1, 2] if op == 'CCZ' else [0]
        choices = []
        for index in controls:
            q = int(args[index][1:])
            projected = engine.controlled(condition, state.quantum[q])
            if any(mask not in (0, state.domain) for mask in projected.values()):
                continue
            census['sample_classical_controls'] += 1
            target = frozenset(m for m, mask in projected.items() if mask)
            combination = solve_live(target, condition, state.classical, engine)
            if combination is None:
                census['not_in_live_classical_linear_span'] += 1
                continue
            terms = [i for i in range(circuit.num_bits) if combination >> i & 1]
            constant = bool(combination >> circuit.num_bits & 1)
            choices.append((len(terms), constant, q, index, terms, target))
        if not choices:
            return
        _, constant, q, index, terms, target = min(choices, key=lambda v: (v[0], v[1]))
        hits.append({'start_index': state.start_index, 'source_line': state.line,
                     'op': op, 'removed_quantum_control': q,
                     'replacement_op': {'CCX': 'CX', 'CCZ': 'CZ', 'CSWAP': 'SWAP'}[op],
                     'replacement_operands': [v for i, v in enumerate(args) if i != index],
                     'original_inline_condition_bit': local_bit,
                     'live_classical_xor_bits': terms, 'classical_constant': constant,
                     'original_guard_record_monomials_hex': [hex(m) for m in sorted(condition)],
                     'active_control_record_monomials_hex': [hex(m) for m in sorted(target)]})

    trace = trace_program(text, qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
                          input_qubits=[int(str(q)[1:]) for q in circuit.register_data['x']],
                          input_values=values, on_cut=tap)
    return {'source_circuit_sha256': hashlib.sha256(raw).hexdigest(),
            'canonical_text_sha256': hashlib.sha256(text.encode()).hexdigest(),
            'sample_inputs': values, 'sample_count': len(values),
            'census': dict(census), 'hits': hits, 'trace': trace}, circuit, text


def emit(circuit, text, hits):
    import kickmix as km
    by_line = {hit['start_index']: hit for hit in hits}
    output, next_bit = [], circuit.num_bits
    for index, line in enumerate(text.splitlines()):
        if index not in by_line:
            output.append(line)
            continue
        hit = by_line[index]
        bits, constant = hit['live_classical_xor_bits'], hit['classical_constant']
        if not bits and not constant:
            continue
        gate = hit['replacement_op'] + ' ' + ' '.join(hit['replacement_operands'])
        if hit['original_inline_condition_bit'] is not None:
            gate += f' if b{hit["original_inline_condition_bit"]}'
        if not bits:
            output.append(gate)
            continue
        if len(bits) == 1 and not constant:
            control = bits[0]
        else:
            control = next_bit
            next_bit += 1
            output.append(f'BIT_STORE{int(constant)} b{control}')
            output += [f'BIT_INVERT b{control} if b{bit}' for bit in bits]
        output += [f'PUSH_CONDITION if b{control}', gate, 'POP_CONDITION']
    return km.Circuit('\n'.join(output) + '\n')


def run(path, directory, rounds=3):
    directory.mkdir(parents=True, exist_ok=True)
    values = set(range(1, 4097))
    values.update(random.Random(20261202).sample(range(1, 3133453), 2048))
    values.add(3133452)
    for exponent in range(11):
        for delta in range(-8, 9):
            value = (1 << (2 * exponent)) + delta
            if 1 <= value <= 3133452:
                values.add(value)
    results = []
    for iteration in range(rounds):
        proposal, circuit, text = propose(path, sorted(values))
        prefix = directory / f'round_{iteration:02d}'
        prefix.with_suffix('.proposals.json').write_text(json.dumps(proposal, indent=2) + '\n')
        if not proposal['hits']:
            results.append({'round': iteration, 'status': 'NO_CLASSICAL_CONTROL_PROPOSALS',
                            'census': proposal['census']})
            break
        candidate = emit(circuit, text, proposal['hits'])
        binary = prefix.with_suffix('.kmb')
        candidate.to_file(binary, format='kmb')
        result = {'round': iteration, 'proposed_gate_replacements': len(proposal['hits']),
                  'candidate_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
                  'qubits_before': circuit.num_qubits, 'qubits_after': candidate.num_qubits,
                  'classical_bits_before': circuit.num_bits, 'classical_bits_after': candidate.num_bits}
        started = time.perf_counter()
        try:
            result['certificate'] = certify_invsqrt.certify(binary)
            result['status'] = 'PASS_FULL_DOMAIN_ALL_RECORDS'
            prefix.with_suffix('.kmx').write_text(str(candidate))
        except (ValueError, RuntimeError) as error:
            result['status'] = 'REJECTED_BY_FULL_DOMAIN_CERTIFICATE'
            result['error'] = str(error)
            binary.unlink()
        result['verification_seconds'] = time.perf_counter() - started
        prefix.with_suffix('.result.json').write_text(json.dumps(result, indent=2) + '\n')
        results.append({k: v for k, v in result.items() if k != 'certificate'})
        if result['status'].startswith('PASS'):
            break
        match = re.search(r'\bx=(\d+)', result.get('error', ''))
        if not match or int(match.group(1)) in values:
            break
        values.add(int(match.group(1)))
    summary = {'status': 'BOUNDED_CLASSICAL_CONTROL_EXTRACTION_COMPLETE',
               'source_circuit_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
               'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'rounds': results,
               'scope': 'Proposal traces enumerate records on sampled actual inputs; acceptance uses the unchanged complete-domain, all-record, exact-phase verifier.'}
    (directory / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    return summary


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('circuit', type=Path)
    parser.add_argument('--output-directory', type=Path, required=True)
    parser.add_argument('--rounds', type=int, default=3)
    args = parser.parse_args()
    print(json.dumps(run(args.circuit, args.output_directory, args.rounds), indent=2))
