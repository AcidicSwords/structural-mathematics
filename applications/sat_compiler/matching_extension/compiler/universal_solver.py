"""Exact all-CNF composition with explicit local conditioning costs.

The original source is translated by the retained constructor. Private padding
is eliminated, duplicate occurrence twins are collapsed by OR, and the acquired
modulator/matching backend decides the remaining disjoint choice source. Full
clause-incidence components are handled independently. Their branch bounds
add as sum_j 2**k_j, where k_j is the acquired deletion size in component j.
This is not a claimed fixed polynomial bound for arbitrary SAT.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from itertools import product
from pathlib import Path
import sys
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'theory'))
from modulator import solve_decomposed, verify_decomposed as verify_modulator_result
from acquired_matching import solve_matching, source, satisfies
from source_translation import construct, reconstruct, Target


@dataclass
class ReducedTarget:
    target: Target
    formula: tuple[tuple[int, ...], ...]
    occurrences: tuple[tuple[int, int], ...]
    eliminated_padding_atoms: int
    collapsed_twins: int


def reduce_constructed_target(target: Target) -> ReducedTarget:
    """Verify the exact constructor layout before eliminating its private factors."""
    expected = construct(target.source)
    if target != expected:
        raise ValueError('The supplied target is not the exact source construction.')
    if target.case != 'occurrences':
        return ReducedTarget(target, target.cnf, (), 0, 0)
    assert len(target.occurrences) % 2 == 0
    occurrences = target.occurrences[::2]
    assert all(target.occurrences[2*i] == target.occurrences[2*i+1]
               for i in range(len(occurrences)))
    blocks = tuple(tuple(i+1 for i, (owner, _) in enumerate(occurrences) if owner == c)
                   for c in range(len(target.source)))
    edges = tuple((-(i+1), -(j+1))
                  for i, (ci, li) in enumerate(occurrences)
                  for j, (cj, lj) in enumerate(occurrences)
                  if i < j and ci != cj and li == -lj)
    return ReducedTarget(target, blocks + edges, occurrences,
                         4 * len(target.occurrences), len(occurrences))


def lift_reduced(reduced: ReducedTarget, values: dict[int, bool]) -> dict[int, bool]:
    if not satisfies(reduced.formula, values):
        raise ValueError('Reduced assignment does not satisfy the retained relation.')
    t = reduced.target
    if t.case != 'occurrences':
        return dict(values)
    out = {}
    for i in range(len(reduced.occurrences)):
        out[2*i+1] = values.get(i+1, False)
        out[2*i+2] = False
    count = len(t.occurrences)
    for a in range(1, count+1):
        b, c, d, e = (count + 4*(a-1) + j for j in range(1,5))
        out.update({b:False, c:True, d:True, e:False})
    assert satisfies(t.cnf, out)
    return out


def project_target(reduced: ReducedTarget, values: dict[int, bool]) -> dict[int, bool]:
    if not satisfies(reduced.target.cnf, values):
        raise ValueError('Target assignment is not a model.')
    if reduced.target.case != 'occurrences':
        return dict(values)
    out = {i+1: values.get(2*i+1,False) or values.get(2*i+2,False)
           for i in range(len(reduced.occurrences))}
    assert satisfies(reduced.formula, out)
    return out


def target_lift_weight(reduced: ReducedTarget, values: dict[int, bool]) -> int:
    """Fiber size in the padded target; it is not a source-model count."""
    if not satisfies(reduced.formula, values):
        return 0
    if reduced.target.case != 'occurrences':
        return 1
    weight = 1
    for i in range(len(reduced.occurrences)):
        weight *= 5 if values.get(i+1,False) else 4
    return weight


@dataclass
class Result:
    status: str
    values: dict[int,bool] = field(default_factory=dict)
    certificate: dict[str,Any] = field(default_factory=dict)
    operations: dict[str,int] = field(default_factory=dict)
    reason: str = ''


def solve_cnf(formula, max_modulator=None):
    f = source(formula)
    target = construct(f)
    reduced = reduce_constructed_target(target)
    backend = solve_decomposed(reduced.formula, max_modulator=max_modulator)
    operations = dict(backend.operations)
    operations.update({
        'source_clauses':len(f), 'source_occurrences':sum(map(len,f)),
        'translated_atoms':target.atom_count,
        'translated_clauses':len(target.cnf),
        'eliminated_padding_atoms':reduced.eliminated_padding_atoms,
        'collapsed_twins':reduced.collapsed_twins,
        'retained_atoms':len({abs(v) for c in reduced.formula for v in c}),
        'retained_clauses':len(reduced.formula),
    })
    certificate = {'backend':backend.certificate, 'case':target.case}
    if backend.status == 'sat':
        padded = lift_reduced(reduced, backend.values)
        values = reconstruct(target, padded)
        assert satisfies(f,values)
        certificate['reduced_witness'] = backend.values
        return Result('sat',values,certificate,operations)
    if backend.status == 'unsat':
        assert verify_modulator_result(reduced.formula,backend)
        return Result('unsat',certificate=certificate,operations=operations)
    return Result('unsupported',certificate=certificate,operations=operations,
                  reason=backend.reason)


def independent_sat(formula):
    f = source(formula)
    variables = sorted({abs(v) for c in f for v in c})
    return any(satisfies(f,dict(zip(variables,bits)))
               for bits in product((False,True),repeat=len(variables)))


def check():
    from collections import Counter
    import hashlib
    import json
    import time
    started = time.monotonic()
    literals = (1,-1,2,-2)
    clauses = [()] + [c for length in range(1,3)
                       for c in product(literals,repeat=length)]
    formulas = [()] + [(c,) for c in clauses] + [(a,b) for a in clauses for b in clauses]
    tally = Counter()
    largest_branch_bound = 0
    for f in formulas:
        out = solve_cnf(f)
        assert out.status in ('sat','unsat')
        assert (out.status == 'sat') == independent_sat(f), (f,out)
        if out.status == 'sat':
            assert satisfies(f,out.values)
        tally['all_cnf_' + out.status] += 1
        tally['all_cnf_cases'] += 1
        largest_branch_bound = max(largest_branch_bound,out.operations['branch_bound'])

    # All raw target models of a translated unit clause check the fiber weights.
    reduced = reduce_constructed_target(construct(((1,),)))
    fibers = Counter()
    for bits in product((False,True),repeat=reduced.target.atom_count):
        w = dict(enumerate(bits,1))
        if satisfies(reduced.target.cnf,w):
            p = project_target(reduced,w)
            fibers[tuple(sorted(p.items()))] += 1
    assert fibers == {((1,True),):5}
    assert target_lift_weight(reduced,{1:True}) == 5
    tally['unit_source_target_models'] = sum(fibers.values())
    return {'status':'PASS',**tally,'largest_branch_bound':largest_branch_bound,
            'seconds':round(time.monotonic()-started,3),
            'implementation_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope':'Complete finite source-CNF tests with empty clauses/formulas, repeats and '
                    'tautologies. Exact universal composition has branch bound sum_j 2^k_j '
                    'over full source-incidence components; '
                    'no universal polynomial runtime is asserted.'}


if __name__ == '__main__':
    import json
    receipt = check()
    Path(__file__).with_name('universal_tests.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))
