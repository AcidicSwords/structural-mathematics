"""Find actual sampled, all-record balanced repair regions for later proof.

These are proposals, not certificates. Input and output quantum polynomials
must agree, phase differences must be sign-only and factor through one saved
classical guard, and changed classical outputs must be dead or overwritten.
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

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE.parent / 'math'), str(ROOT / 'quantum-research/invsqrt')]
from record_trace import trace_program, load_checker
from macro_certificates import parse, reads_writes, Refused


def dead_outputs(lines, start, end, written):
    pending = set(written)
    killed = {}
    scopes = []
    for i in range(end + 1, len(lines)):
        op, args, cond = parse(lines[i])
        reads, writes = reads_writes(lines[i])
        if op == 'POP_CONDITION':
            if not scopes:
                raise Refused('suffix begins inside unmatched condition')
            pending |= scopes.pop()
            continue
        if pending & reads:
            raise Refused(f'live output {sorted(pending & reads)} at {i}')
        if op == 'PUSH_CONDITION':
            scopes.append(set(pending))
        elif cond is None:
            if not scopes:
                for bit in pending & writes:
                    killed[bit] = i
            pending -= writes
        if not pending and not scopes:
            break
    return killed, sorted(pending)


def sign_difference(before, after):
    # A difference of sign-only coefficients is XOR in the high bitplane.
    result = {}
    for monomial in before.keys() | after.keys():
        a = before.get(monomial, (0, 0, 0))
        b = after.get(monomial, (0, 0, 0))
        if a[:2] != b[:2]:
            return None
        mask = a[2] ^ b[2]
        if mask:
            result[monomial] = mask
    return result


def discover(path, sample_count=2048, max_span=300):
    import kickmix as km
    raw = path.read_bytes()
    c = km.Circuit.from_file(io.BytesIO(raw))
    text = str(c)
    lines = text.splitlines()
    seed = 20261202
    values = sorted(random.Random(seed).sample(range(1, 3133453), sample_count))
    values[0] = 1
    values[-1] = 3133452
    pending = []
    candidates = []
    rejection_counts = Counter()
    counts = Counter()

    def tap(s):
        nonlocal pending
        assert s.phase is not None
        pending = [p for p in pending if s.start_index - p['start'] <= max_span]
        if s.stack_depth or s.active != frozenset({0}):
            return
        completed = []
        for p in pending:
            if s.start_index <= p['start'] + 1 or s.quantum != p['quantum']:
                continue
            delta = sign_difference(p['phase'], s.phase)
            if delta is None:
                continue
            nonconstant_guard = p['guard'] - {0}
            if set(delta) != nonconstant_guard or not delta or len(set(delta.values())) != 1:
                continue
            mask = next(iter(delta.values()))
            start, end = p['start'], s.start_index - 1
            written = {b for line in lines[start:end + 1] for b in reads_writes(line)[1]}
            # Outputs with unchanged record-polynomial values need no liveness waiver.
            changed = {b for b in written if p['classical'][b] != s.classical[b]}
            try:
                overwritten, unread = dead_outputs(lines, start, end, changed)
            except Refused:
                rejection_counts['live_classical_outputs'] += 1
                continue
            ops = Counter(parse(line)[0] for line in lines[start:end + 1])
            item = {'start_index': start, 'end_index': end,
                    'condition_bit': p['condition_bit'],
                    'guard_record_monomials_hex': [hex(m) for m in sorted(p['guard'])],
                    'guard_has_constant': 0 in p['guard'],
                    'target_sample_mask_hex': hex(mask),
                    'source_block_sha256': hashlib.sha256('\n'.join(lines[start:end + 1]).encode()).hexdigest(),
                    'written_cbits': sorted(written), 'changed_cbits': sorted(changed),
                    'unconditional_overwrite_indices': overwritten,
                    'unread_until_circuit_end': unread,
                    'static_toffoli_like': sum(ops[x] for x in ('CCX', 'CCZ', 'CSWAP')),
                    'operation_counts': dict(ops),
                    'quantum_restored_on_samples_all_records': True,
                    'record_phase_delta_factorized_on_samples': True,
                    'deterministic_phase_delta_checked': False}
            candidates.append(item)
            completed.append(p)
        if completed:
            pending = [p for p in pending if p not in completed]
        op, args, cond = parse(s.line)
        if op == 'CCX' and cond is not None:
            counts['conditional_ccx_starts'] += 1
            guard = s.classical[cond]
            if not guard or guard == frozenset({0}):
                return
            pending.append({'start': s.start_index, 'condition_bit': cond,
                            'quantum': s.quantum, 'classical': s.classical,
                            'phase': s.phase, 'guard': guard})

    trace = trace_program(text, qubit_count=c.num_qubits, bit_count=c.num_bits,
                          input_qubits=[int(str(q)[1:]) for q in c.register_data['x']],
                          input_values=values, on_cut=tap, include_phase=True)
    return {'status': 'BALANCED_REGION_PROPOSALS_REQUIRE_FULL_PROOF',
            'circuit_sha256': hashlib.sha256(raw).hexdigest(),
            'canonical_text_sha256': hashlib.sha256(text.encode()).hexdigest(),
            'source_path': str(path), 'sample_inputs': values,
            'sample_count': len(values), 'max_span': max_span,
            'counts': dict(counts), 'rejection_counts': dict(rejection_counts),
            'candidate_count': len(candidates), 'candidates': candidates,
            'trace': trace,
            'limitations': ['Input sampling proposes regions only.',
                           'Deterministic phase is absent from trace and must be checked on final candidate.',
                           'Every replacement requires the immutable full-domain composite verifier.']}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('circuit', type=Path)
    ap.add_argument('--samples', type=int, default=2048)
    ap.add_argument('--max-span', type=int, default=300)
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    r = discover(args.circuit, args.samples, args.max_span)
    r['discovery_source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    args.output.write_text(json.dumps(r, indent=2) + '\n')
    print(json.dumps({k: r[k] for k in ('status', 'sample_count', 'counts', 'rejection_counts', 'candidate_count')}, indent=2))
    print(json.dumps([{k: x[k] for k in ('start_index', 'end_index', 'condition_bit', 'static_toffoli_like')}
                      for x in r['candidates'][:15]], indent=2))


if __name__ == '__main__':
    main()
