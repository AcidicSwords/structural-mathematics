"""Exact expected gate counts from independent padded HMR records.

Classical control in the admitted circuit language depends only on previous
fresh X-measurement outcomes. The probability of each guard is evaluated as a
Boolean function, preserving correlations. This is not an official score.
"""
from __future__ import annotations
import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'math'))
from record_trace import trace_program, load_checker


def probability(poly):
    if not poly:
        return Fraction(0)
    if poly == frozenset({0}):
        return Fraction(1)
    nonlinear = 0
    singleton = 0
    for m in poly:
        if m.bit_count() == 1:
            singleton |= m
        elif m:
            nonlinear |= m
    # An otherwise absent independent bit balances any Boolean function.
    if singleton & ~nonlinear:
        return Fraction(1, 2)
    all_variables = nonlinear | singleton
    n = all_variables.bit_count()
    if n > 20:
        raise ValueError(f'nonlinear guard has {n} variables; exact enumeration cap')
    ids = [i for i in range(all_variables.bit_length()) if all_variables >> i & 1]
    size = 1 << n
    full = (1 << size) - 1
    columns = {}
    for i, v in enumerate(ids):
        step = 1 << i
        columns[v] = (full // ((1 << (2 * step)) - 1)) * (((1 << step) - 1) << step)
    result = 0
    for monomial in poly:
        term = full
        while monomial:
            low = monomial & -monomial
            term &= columns[low.bit_length() - 1]
            monomial ^= low
        result ^= term
    return Fraction(result.bit_count(), size)


def count(path):
    import kickmix as km
    raw = path.read_bytes()
    c = km.Circuit.from_file(io.BytesIO(raw))
    text = str(c)
    engine = load_checker().Engine(1)
    counts = defaultdict(Fraction)
    cached = {}
    support_max = 0

    def tap(state):
        nonlocal support_max
        tokens = state.line.split()
        if not tokens:
            return
        op, args = tokens[0], tokens[1:]
        if op not in {'CCX', 'CCZ', 'CSWAP', 'Z_POW'}:
            return
        condition = state.active
        if 'if' in args:
            condition = engine.cmul(condition, state.classical[int(args[-1][1:])])
            args = args[:-2]
        if condition not in cached:
            cached[condition] = probability(condition)
            bits = 0
            for m in condition:
                bits |= m
            support_max = max(support_max, bits.bit_count())
        p = cached[condition]
        if op == 'Z_POW':
            denominator = Fraction(args[1]).denominator
            if denominator == 4:
                counts['T_like'] += p
            elif denominator > 4:
                counts['arbitrary_Z_rotations'] += p
        else:
            counts['Toffoli_like'] += p
            counts[op] += p

    trace = trace_program(text, qubit_count=c.num_qubits, bit_count=c.num_bits,
                          input_qubits=[int(str(q)[1:]) for q in c.register_data['x']],
                          input_values=[1], on_cut=tap)
    stats = c.operation_statistics()
    return {'status': 'EXACT_EXPECTED_GATE_COUNTS', 'official_score': None,
            'circuit_sha256': hashlib.sha256(raw).hexdigest(),
            'qubits': c.num_qubits,
            'static_Toffoli_like': stats.num_toffoli_like,
            'static_T_like': stats.num_t_like,
            'static_arbitrary_Z_rotations': stats.num_z_pow(min_clifford_hierarchy_level=4),
            'expected': {k: {'numerator': v.numerator, 'denominator': v.denominator,
                             'decimal': float(v)} for k, v in sorted(counts.items())},
            'unique_guard_functions': len(cached), 'maximum_guard_variable_support': support_max,
            'trace': trace,
            'scope': 'Expected executed counts over uniform independent padded HMR outcomes. Classical guards contain no data-input variables; preserving their polynomial correlations makes these expectations independent of x. No rotation-synthesis charge or official metric is evaluated.'}


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('circuit', type=Path)
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    report = count(args.circuit)
    report['cost_checker_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'trace'}, indent=2))
