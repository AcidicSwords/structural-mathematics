"""Delete instructions whose classical guard is the zero Boolean polynomial.

Only classical record algebra decides deletion; input samples do not decide
whether a guard is false. The emitted circuit must also pass the unchanged
complete-domain/all-record/exact-phase verifier. Expected executed gate cost
is unchanged because every removed instruction was already inactive.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import io
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE.parent / 'math'), str(ROOT / 'quantum-research')]
from record_trace import trace_program, load_checker
import certify_invsqrt
from exact_record_gate_cost import count as exact_gate_count


def compact_empty_scopes(indexed):
    stack = [[]]
    openers = []
    for index, line in indexed:
        op = line.split()[0] if line.split() else ''
        if op == 'PUSH_CONDITION':
            openers.append((index, line))
            stack.append([])
        elif op == 'POP_CONDITION':
            body = stack.pop()
            opener = openers.pop()
            if body:
                stack[-1].extend([opener] + body + [(index, line)])
        else:
            stack[-1].append((index, line))
    if openers or len(stack) != 1:
        raise ValueError('unbalanced scope')
    return stack[0]


def optimize(path, prefix):
    import kickmix as km
    raw = path.read_bytes()
    c = km.Circuit.from_file(io.BytesIO(raw))
    text = str(c)
    lines = text.splitlines()
    engine = load_checker().Engine(1)
    removed = set()
    removed_counts = Counter()

    def tap(state):
        tokens = state.line.split()
        if not tokens or tokens[0] in {'REGISTER', 'APPEND_TO_REGISTER', 'INFO_TAG',
                                       'PUSH_CONDITION', 'POP_CONDITION'}:
            return
        condition = state.active
        if 'if' in tokens:
            condition = engine.cmul(condition, state.classical[int(tokens[-1][1:])])
        if not condition:
            removed.add(state.start_index)
            removed_counts[tokens[0]] += 1

    trace = trace_program(text, qubit_count=c.num_qubits, bit_count=c.num_bits,
                          input_qubits=[int(str(q)[1:]) for q in c.register_data['x']],
                          input_values=[1], on_cut=tap)
    kept = compact_empty_scopes([(i, line) for i, line in enumerate(lines) if i not in removed])
    kept_indices = {i for i, _ in kept}
    for i, line in enumerate(lines):
        if i not in kept_indices and i not in removed:
            removed_counts[line.split()[0]] += 1
    rewritten = '\n'.join(line for _, line in kept) + '\n'
    candidate = km.Circuit(rewritten)
    prefix.parent.mkdir(parents=True, exist_ok=True)
    binary = prefix.with_suffix('.kmb')
    candidate.to_file(binary, format='kmb')
    prefix.with_suffix('.kmx').write_text(str(candidate))
    started = time.perf_counter()
    certificate = certify_invsqrt.certify(binary)
    before_cost = exact_gate_count(path)
    after_cost = exact_gate_count(binary)
    if before_cost['expected'] != after_cost['expected']:
        raise ValueError('removing inactive instructions changed expected executed gate counts')
    result = {'status': 'PASS_EXACT_DEAD_GUARD_CLEANUP',
              'source_circuit_sha256': hashlib.sha256(raw).hexdigest(),
              'candidate_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
              'source_bytes': len(raw), 'candidate_bytes': binary.stat().st_size,
              'source_canonical_lines': len(lines),
              'candidate_canonical_lines': len(str(candidate).splitlines()),
              'removed_source_indices': [i for i in range(len(lines)) if i not in kept_indices],
              'removed_operation_counts': dict(sorted(removed_counts.items())),
              'qubits_before': c.num_qubits, 'qubits_after': candidate.num_qubits,
              'static_Toffoli_like_before': c.operation_statistics().num_toffoli_like,
              'static_Toffoli_like_after': candidate.operation_statistics().num_toffoli_like,
              'expected_gate_counts_before': before_cost['expected'],
              'expected_gate_counts_after': after_cost['expected'],
              'expected_Toffoli_change': 0, 'official_score': None,
              'guard_analysis': trace, 'certificate': certificate,
              'validation_seconds': time.perf_counter() - started,
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'scope': 'False guards proved as exact Boolean polynomials in HMR records, independently of data input. Empty scope markers then removed structurally. Complete functional certificate passes on every legal input and every padded record of the resulting circuit. Smaller code; no quantum resource or official-score improvement is claimed.'}
    prefix.with_suffix('.json').write_text(json.dumps(result, indent=2) + '\n')
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('circuit', type=Path)
    parser.add_argument('--output-prefix', type=Path, required=True)
    args = parser.parse_args()
    result = optimize(args.circuit, args.output_prefix)
    keys = ['status', 'source_bytes', 'candidate_bytes', 'source_canonical_lines',
            'candidate_canonical_lines', 'removed_operation_counts', 'qubits_before',
            'qubits_after', 'static_Toffoli_like_before', 'static_Toffoli_like_after',
            'expected_Toffoli_change', 'validation_seconds']
    print(json.dumps({key: result[key] for key in keys}, indent=2))
