"""Independent exhaustive semantic tests for acquisition, certificates and lifts."""
from __future__ import annotations

from collections import Counter
from copy import deepcopy
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import time

from acquired_matching import (acquire, block_boundary, read_certificate,
                              satisfies, solve_matching, verify_result)


def partitions(items):
    if not items:
        yield ()
        return
    a, *rest = items
    for p in partitions(rest):
        yield ((a,),) + p
        for j in range(len(p)):
            yield p[:j] + ((a,) + p[j],) + p[j + 1:]


def models(f, atoms):
    return [dict(zip(atoms, bits)) for bits in product((False, True), repeat=len(atoms))
            if satisfies(f, dict(zip(atoms, bits)))]


def check():
    started = time.monotonic()
    tally = Counter()
    for n in range(5):
        atoms = tuple(range(1, n + 1))
        pairs = tuple(combinations(atoms, 2))
        for blocks in partitions(list(atoms)):
            for bits in product((False, True), repeat=len(pairs)):
                edges = tuple(e for e, flag in zip(pairs, bits) if flag)
                f = blocks + tuple((-a, -b) for a, b in edges)
                expected = models(f, atoms)
                out = solve_matching(f)
                tally['source_formulas'] += 1
                tally['source_' + out.status] += 1
                if out.status == 'unsupported':
                    continue
                assert (out.status == 'sat') == bool(expected), (f, out, expected)
                assert verify_result(f, out)
                acq, _ = acquire(f)
                assert acq is not None
                if out.status == 'sat':
                    assert satisfies(f, out.values)
                    bad = deepcopy(out.certificate)
                    bad['picks'] = bad['picks'] + [n + 1]
                    assert read_certificate(acq, bad).status == 'unsupported'
                else:
                    bad = {'kind': 'hall', 'demand': []}
                    assert read_certificate(acq, bad).status == 'unsupported'
                tally['corrupted_certificates_rejected'] += 1

    # Source ownership matters even when every exclusion component is a clique.
    overlap = ((1, 3), (1, 4), (1, 5), (2, 3),
               (-1, -2), (-3, -4), (-3, -5), (-4, -5))
    assert models(overlap, (1, 2, 3, 4, 5))
    assert solve_matching(overlap).status == 'unsupported'
    tally['missing_ownership_controls'] += 1

    # Exact block boundary and both distinct notions of lift count.
    for hidden_n in range(4):
        hidden = tuple(range(1, hidden_n + 1))
        exterior = (101, 102, 103)
        pairs = tuple(product(hidden, exterior))
        for bits in product((False, True), repeat=len(pairs)):
            edges = tuple(e for e, flag in zip(pairs, bits) if flag)
            for values in product((False, True), repeat=3):
                outside = dict(zip(exterior, values))
                answer = block_boundary(hidden, edges, outside)
                lifts = []
                for local in product((False, True), repeat=hidden_n):
                    selected = dict(zip(hidden, local))
                    if (any(local) and all(not selected[a] or not outside[u]
                                          for a, u in edges)):
                        lifts.append(selected)
                assert answer['support'] == bool(lifts)
                assert answer['raw_lifts'] == len(lifts)
                assert answer['selector_lifts'] == sum(sum(v.values()) == 1 for v in lifts)
                if lifts:
                    assert answer['witness'] in lifts
                tally['boundary_cases'] += 1

    for m in (2, 4):
        f = tuple(tuple(3*i+c+1 for c in range(3)) for i in range(m)) + tuple(
            (-(3*i+c+1), -(3*j+c+1))
            for i in range(m) for j in range(i+1, m) for c in range(3))
        out = solve_matching(f)
        assert out.status == ('sat' if m == 2 else 'unsat')
        if m == 2:
            ms = models(f, tuple(range(1, 7)))
            assert len(ms) == 12
            assert sum(sum(v.values()) == 2 for v in ms) == 6
        tally['previous_fixed_points_resolved'] += 1

    # A larger recognized instance exercises actual source acquisition and readout.
    m, colors = 80, 80
    f = tuple(tuple(colors*i+c+1 for c in range(colors)) for i in range(m)) + tuple(
        (-(colors*i+c+1), -(colors*j+c+1))
        for i in range(m) for j in range(i+1, m) for c in range(colors))
    out = solve_matching(f)
    assert out.status == 'sat' and satisfies(f, out.values)
    return {'status': 'PASS', **tally,
            'large_matching': {'variables': m*colors, 'clauses': len(f),
                               'operations': out.operations},
            'seconds': round(time.monotonic()-started, 3),
            'implementation_sha256': hashlib.sha256(
                Path(__file__).with_name('acquired_matching.py').read_bytes()).hexdigest(),
            'scope': 'Finite exhaustive semantic checks, corrupted certificate checks, '
                     'exact local lift counts, and one large source-acquired matching. '
                     'These do not replace general formal proofs or prove universal polynomial SAT.'}


if __name__ == '__main__':
    receipt = check()
    Path(__file__).with_name('matching_tests.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps(receipt, indent=2))
