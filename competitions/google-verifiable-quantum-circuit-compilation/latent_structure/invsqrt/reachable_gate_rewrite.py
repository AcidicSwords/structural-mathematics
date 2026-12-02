"""Find affine live-wire replacements of nonlinear gates on actual reachable states.

The discovery trace preserves every measurement record but restricts actual
input integers. Only the existing unchanged complete-input/all-record/phase
certificate can accept an emitted circuit. No core theorem is assumed to
manufacture a small invariant linear carrier for this nonlinear program.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import io
import itertools
import json
from pathlib import Path
import random
import sys
import time

HERE = Path(__file__).resolve().parent
COMP = HERE.parents[1]
PHASE_ROOT = COMP / 'structure_transport/phase'
sys.path.insert(0, str(PHASE_ROOT))
from phase_runtime import load_checker, trace_program, certify_invsqrt
from exact_record_gate_cost import count as exact_gate_cost
import kickmix as km

DEFAULT_SOURCE = COMP / 'structure_transport/reference_inputs/invsqrt.kmb'


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def xor(a, b):
    result = dict(a)
    for m, v in b.items():
        value = result.get(m, 0) ^ v
        if value:
            result[m] = value
        else:
            result.pop(m, None)
    return result


def pivot(value):
    if not value:
        return None
    key = max(value)
    return key, value[key].bit_length()-1


def solve(target, generators):
    """Exact Gaussian elimination on record monomials × input truth-table lanes."""
    basis = {}
    for i, column in enumerate(generators):
        value = dict(column)
        coefficients = 1 << i
        while value:
            key = pivot(value)
            if key not in basis:
                basis[key] = value, coefficients
                break
            old, old_coefficients = basis[key]
            value = xor(value, old)
            coefficients ^= old_coefficients
    result = 0
    value = dict(target)
    while value:
        key = pivot(value)
        if key not in basis:
            return None, len(basis)
        old, coefficients = basis[key]
        value = xor(value, old)
        result ^= coefficients
    return result, len(basis)


def proposal(path, values):
    circuit = km.Circuit.from_file(io.BytesIO(path.read_bytes()))
    text = str(circuit)
    engine = load_checker().Engine((1 << len(values))-1)
    census = Counter()
    hits = []

    def tap(state):
        tokens = state.line.split()
        if not tokens or tokens[0] not in {'CCX', 'CCZ', 'CSWAP'}:
            return
        op, arguments = tokens[0], tokens[1:]
        inline = None
        condition = state.active
        if 'if' in arguments:
            inline = arguments[-1]
            condition = engine.cmul(condition, state.classical[int(inline[1:])])
            arguments = arguments[:-2]
        census['paid_instructions'] += 1
        if not condition:
            census['identically_false_guards'] += 1
            return
        ids = [int(q[1:]) for q in arguments]
        q = state.quantum
        if op == 'CCX':
            target = engine.qmul(q[ids[0]], q[ids[1]])
            excluded = {ids[2]}
        elif op == 'CSWAP':
            target = engine.qmul(q[ids[0]], xor(q[ids[1]], q[ids[2]]))
            excluded = {ids[1], ids[2]}
        else:
            target = engine.qmul(engine.qmul(q[ids[0]], q[ids[1]]), q[ids[2]])
            excluded = set()
        target = engine.controlled(condition, target)
        labels, generators = [()], [engine.controlled(condition, {0: state.domain})]
        for i in range(circuit.num_qubits):
            if i not in excluded:
                labels.append((i,))
                generators.append(engine.controlled(condition, q[i]))
        if op == 'CCZ':
            for a, b in itertools.combinations(range(circuit.num_qubits), 2):
                labels.append((a,b))
                generators.append(engine.controlled(condition, engine.qmul(q[a], q[b])))
        expression, rank = solve(target, generators)
        census[op+'_tested'] += 1
        if expression is None:
            census[op+'_outside_live_span'] += 1
            return
        chosen = [labels[i] for i in range(len(labels)) if expression >> i & 1]
        # Independent transcript replay of the inferred linear relation.
        recomputed = {}
        for i in range(len(labels)):
            if expression >> i & 1:
                recomputed = xor(recomputed, generators[i])
        if recomputed != target:
            raise AssertionError('inferred relation did not replay')
        lines = []
        for factors in chosen:
            if op == 'CCX':
                line = f'X q{ids[2]}' if not factors else f'CX q{factors[0]} q{ids[2]}'
                lines.append(line)
            elif op == 'CSWAP':
                for t in ids[1:]:
                    line = f'X q{t}' if not factors else f'CX q{factors[0]} q{t}'
                    lines.append(line)
            else:
                line = 'NEG' if not factors else ('Z' if len(factors)==1 else 'CZ') + ' ' + ' '.join(f'q{i}' for i in factors)
                lines.append(line)
        if inline is not None:
            lines = [line + ' if ' + inline for line in lines]
        hit = {'line_number': state.start_index, 'source_instruction': state.line,
               'replacement_instructions': lines, 'span_rank': rank,
               'expression': [list(v) for v in chosen],
               'active_guard_monomials': [hex(m) for m in sorted(condition)],
               'op': op}
        hits.append(hit)
        print(json.dumps({'hit': state.start_index, 'op': op, 'replacement': lines}), flush=True)

    trace = trace_program(text, qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
                          input_qubits=[int(str(q)[1:]) for q in circuit.register_data['x']],
                          input_values=values, on_cut=tap, max_seconds=300)
    return {'status':'PROPOSAL_ONLY', 'source_sha256':digest(path),
            'program_sha256':digest(__file__), 'sample_count':len(values),
            'sample_inputs':values, 'census':dict(census), 'hits':hits, 'trace':trace}, circuit


def emit(circuit, hits):
    lookup = {h['line_number']:h for h in hits}
    output = []
    for i, line in enumerate(str(circuit).splitlines()):
        hit = lookup.get(i)
        if hit is None:
            output.append(line)
        else:
            if line != hit['source_instruction']:
                raise ValueError('source line changed')
            output.extend(hit['replacement_instructions'])
    return km.Circuit('\n'.join(output)+'\n')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source', type=Path, default=DEFAULT_SOURCE)
    ap.add_argument('--output', type=Path, default=HERE/'reachable_rewrite')
    ap.add_argument('--random-inputs', type=int, default=2048)
    ap.add_argument('--no-certify', action='store_true')
    args = ap.parse_args()
    values = set(range(1,4097))
    values.update(random.Random(20261203).sample(range(1,3_133_453),args.random_inputs))
    for e in range(22):
        for delta in range(-8,9):
            v = (1 << e) + delta
            if 1 <= v <= 3_133_452:
                values.add(v)
    values.add(3_133_452)
    report, circuit = proposal(args.source,sorted(values))
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.with_suffix('.proposals.json').write_text(json.dumps(report,indent=2)+'\n')
    summary = {k:report[k] for k in ['source_sha256','program_sha256','sample_count','census']}
    summary['proposal_count'] = len(report['hits'])
    if not report['hits']:
        summary['status'] = 'NO_LIVE_AFFINE_REPLACEMENTS'
    elif args.no_certify:
        summary['status'] = 'UNCERTIFIED_PROPOSALS'
    else:
        candidate = emit(circuit,report['hits'])
        output = args.output.with_suffix('.kmb')
        candidate.to_file(output,format='kmb')
        try:
            summary['certificate'] = certify_invsqrt.certify(output)
            summary['status'] = 'PASS_FULL_DOMAIN_ALL_RECORDS'
            summary['before'] = exact_gate_cost(args.source)
            summary['after'] = exact_gate_cost(output)
        except (ValueError,RuntimeError) as exc:
            summary['status'] = 'REJECTED_BY_EXACT_CERTIFICATE'
            summary['error'] = str(exc)
            output.unlink()
    args.output.with_suffix('.result.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps({k:v for k,v in summary.items() if k not in {'certificate','before','after'}},indent=2))


if __name__ == '__main__':
    main()
