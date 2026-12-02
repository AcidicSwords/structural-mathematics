"""Bounded collective cancellation test on actual balanced repair regions.

Columns are exact sampled input/record phase coefficients, modulo signs that
depend on measurement records alone. Full column rank on actual inputs rules
out deleting a nonempty subset with record-only phase compensation. A kernel
relation is only a proposal, especially when source intervals overlap.
"""
from __future__ import annotations
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import time


def analyze(path, combination_cap=20000):
    report = json.loads(path.read_text())
    regions = report['candidates']
    width = report['sample_count']
    domain = (1 << width) - 1
    monomials = sorted({int(m, 16) for r in regions for m in r['guard_record_monomials_hex'] if int(m, 16)})
    positions = {m: i for i, m in enumerate(monomials)}
    columns = []
    for r in regions:
        mask = int(r['target_sample_mask_hex'], 16)
        normalized = mask ^ (domain if mask & 1 else 0)
        value = 0
        for h in r['guard_record_monomials_hex']:
            m = int(h, 16)
            if m:
                value ^= normalized << (positions[m] * width)
        columns.append(value)
    basis, kernel = {}, []
    started = time.perf_counter()
    for i, column in enumerate(columns):
        value, combination = column, 1 << i
        while value:
            pivot = value.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = (value, combination)
                break
            old, indices = basis[pivot]
            value ^= old
            combination ^= indices
        if not value:
            kernel.append(combination)

    def support(mask):
        return [i for i in range(len(regions)) if mask >> i & 1]

    def disjoint(ids):
        ordered = sorted((regions[i]['start_index'], regions[i]['end_index']) for i in ids)
        return all(a[1] < b[0] for a, b in zip(ordered, ordered[1:]))

    candidates, seen, evaluated = [], set(), 0
    for order in range(1, min(3, len(kernel)) + 1):
        for generators in itertools.combinations(kernel, order):
            if evaluated >= combination_cap:
                break
            evaluated += 1
            relation = 0
            for vector in generators:
                relation ^= vector
            if relation in seen:
                continue
            seen.add(relation)
            ids = support(relation)
            if not ids or not disjoint(ids):
                continue
            residual = 0
            for i in ids:
                residual ^= columns[i]
            assert residual == 0
            candidates.append({'region_indices': ids,
                               'source_intervals': [[regions[i]['start_index'], regions[i]['end_index']] for i in ids],
                               'static_toffoli_like_removed_proposed': sum(regions[i]['static_toffoli_like'] for i in ids),
                               'record_only_NEG_at_regions': [i for i in ids if int(regions[i]['target_sample_mask_hex'], 16) & 1]})
        if evaluated >= combination_cap:
            break
    return {'status': 'FULL_COLUMN_RANK_NO_COLLECTIVE_DELETION' if not kernel else 'KERNEL_RELATIONS_REQUIRE_FULL_PROOF',
            'region_source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'source_circuit_sha256': report['circuit_sha256'],
            'actual_sample_count': width, 'columns': len(columns),
            'record_monomials': len(monomials), 'rank': len(basis), 'kernel_dimension': len(kernel),
            'kernel_basis_supports': [support(k) for k in kernel],
            'disjoint_candidate_count': len(candidates), 'candidates': candidates,
            'kernel_generator_combinations_checked': evaluated,
            'kernel_generator_combination_cap': combination_cap,
            'maximum_kernel_generators_combined': 3,
            'seconds': time.perf_counter() - started,
            'scope': 'Necessary condition for deleting source-disjoint sampled phase-only regions, allowing record-only NEG compensation. Constant-record phase was not recorded by discovery and remains a final verification obligation. This does not rule out replacement by later quantum phase features, Z4 Clifford identities, or a different arithmetic architecture.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('regions', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    result = analyze(args.regions)
    result['analyzer_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k not in ('kernel_basis_supports', 'candidates')}, indent=2))
    print(json.dumps(result['candidates'][:5], indent=2))
