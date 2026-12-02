"""Search current real repair regions for later single cheap observations.

Observations may depend on measurement records. Such a value can sometimes
already encode the entire record-weighted debt, requiring an unconditional
Z/CZ. Deterministic observations instead retain the saved original guard.
All results are sampled proposals requiring the full composite verifier.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'math'))
from record_trace import trace_program, load_checker


def key(poly):
    return tuple(sorted(poly.items()))


def scan(circuit_path, region_path):
    import kickmix as km
    raw = circuit_path.read_bytes()
    c = km.Circuit.from_file(io.BytesIO(raw))
    text = str(c)
    r = json.loads(region_path.read_text())
    if hashlib.sha256(raw).hexdigest() != r['circuit_sha256']:
        raise ValueError('region/circuit binding mismatch')
    if hashlib.sha256(text.encode()).hexdigest() != r['canonical_text_sha256']:
        raise ValueError('canonical binding mismatch')
    values = r['sample_inputs']
    domain = (1 << len(values)) - 1
    e = load_checker().Engine(domain)
    deterministic = {}
    full_debt = {}
    release = set()
    targets = r['candidates']
    for i, item in enumerate(targets):
        f = int(item['target_sample_mask_hex'], 16)
        guard = frozenset(int(m, 16) for m in item['guard_record_monomials_hex'])
        for complement in (False, True):
            mask = f ^ (domain if complement else 0)
            deterministic.setdefault(mask, []).append((i, complement))
            debt = e.controlled(guard, {0: mask} if mask else {})
            full_debt.setdefault(key(debt), []).append((i, complement))
        release.add(item['end_index'] + 1)
    hits = []
    seen = set()
    previous = None
    feature_evaluations = {'single': 0, 'pair': 0}

    def consider(poly, wires, state):
        if not poly:
            return
        feature_evaluations['single' if len(wires) == 1 else 'pair'] += 1
        proposals = [(i, comp, False) for i, comp in full_debt.get(key(poly), ())]
        if not any(poly):
            proposals += [(i, comp, True) for i, comp in deterministic.get(poly.get(0, 0), ())]
        for i, complement, needs_guard in proposals:
            if i in seen or state.start_index <= targets[i]['end_index']:
                continue
            seen.add(i)
            hits.append({'region_index': i, 'start_index': targets[i]['start_index'],
                         'end_index': targets[i]['end_index'],
                         'condition_bit': targets[i]['condition_bit'],
                         'source_block_sha256': targets[i]['source_block_sha256'],
                         'replacement_cut': state.start_index,
                         'replacement_qubits': list(wires),
                         'replacement_guarded': needs_guard,
                         'add_guarded_NEG': complement,
                         'static_toffoli_like_removed': targets[i]['static_toffoli_like']})

    def tap(s):
        nonlocal previous
        if s.stack_depth or s.active != frozenset({0}):
            return
        if s.start_index < min(release):
            return
        current = s.quantum
        changed = range(len(current)) if previous is None or s.start_index in release else [
            q for q in range(len(current)) if current[q] != previous[q]]
        previous = current
        pairs = set()
        for q in changed:
            consider(current[q], (q,), s)
            for t in range(len(current)):
                if q == t:
                    continue
                a, b = sorted((q, t))
                if (a, b) in pairs:
                    continue
                pairs.add((a, b))
                consider(e.qmul(current[a], current[b]), (a, b), s)

    started = time.perf_counter()
    trace = trace_program(text, qubit_count=c.num_qubits, bit_count=c.num_bits,
                          input_qubits=[int(str(q)[1:]) for q in c.register_data['x']],
                          input_values=values, on_cut=tap)
    return {'status': 'TEMPORAL_SINGLE_FEATURE_PROPOSALS_REQUIRE_FULL_PROOF',
            'circuit_sha256': r['circuit_sha256'],
            'region_source_sha256': hashlib.sha256(region_path.read_bytes()).hexdigest(),
            'sample_count': len(values), 'target_regions': len(targets),
            'candidate_count': len(hits), 'feature_evaluations': feature_evaluations,
            'hits': hits, 'trace': trace, 'seconds': time.perf_counter() - started,
            'limitations': ['Only a single later Z or CZ observation, with optional guarded sign.',
                           'No emitted candidate is accepted by this sampled scan.']}


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('circuit', type=Path)
    ap.add_argument('regions', type=Path)
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    result = scan(args.circuit, args.regions)
    result['scanner_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k not in ('hits', 'trace')}, indent=2))
    print(json.dumps(result['hits'], indent=2))
