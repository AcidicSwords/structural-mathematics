"""Source-acquired matching after conditioning an induced-P3 deletion set.

This is a complete algorithm for the declared disjoint-positive-block grammar
when no budget is imposed, with at most 2**k matching leaves. It is polynomial
on an acquired k=O(log N) class, not a universal polynomial SAT algorithm.
Every rejection consists of a covering list of explicit conflicts/Hall deficits.
"""
from __future__ import annotations

from dataclasses import dataclass, field, asdict
from itertools import combinations
from pathlib import Path
import sys
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'compiler'))
from acquired_matching import source, satisfies, solve_matching, acquire, read_certificate


@dataclass
class ModulatorOutcome:
    status: str
    values: dict[int, bool] = field(default_factory=dict)
    certificate: dict[str, Any] = field(default_factory=dict)
    operations: dict[str, int] = field(default_factory=dict)
    reason: str = ''


def parse_blocks(formula):
    f = source(formula)
    blocks, edges, owners = [], set(), {}
    for clause in f:
        if all(v > 0 for v in clause):
            b = tuple(dict.fromkeys(clause))
            if any(v in owners for v in b):
                return None
            for v in b:
                owners[v] = len(blocks)
            blocks.append(b)
        elif len(clause) == 2 and all(v < 0 for v in clause):
            a, b = sorted((-clause[0], -clause[1]))
            if a == b:
                return None
            edges.add((a,b))
        else:
            return None
    atoms = tuple(sorted({abs(v) for c in f for v in c}))
    return f, tuple(blocks), frozenset(edges), atoms


def induced_path(vertices, edges):
    """Return an actual three-vertex path; all three pair tests are explicit."""
    visits = 0
    for triple in combinations(vertices, 3):
        visits += 1
        a,b,c = triple
        pairs = [(a,b),(a,c),(b,c)]
        present = [pair in edges for pair in pairs]
        if sum(present) == 2:
            return triple, visits
    return None, visits


def acquire_modulator(atoms, edges):
    """Greedy disjoint obstruction packing; its union is a 3-approximate modulator."""
    remaining, packing = set(atoms), []
    scans = 0
    while True:
        triple, visits = induced_path(sorted(remaining), edges)
        scans += visits
        if triple is None:
            break
        packing.append(triple)
        remaining.difference_update(triple)
    deleted = tuple(sorted(set(atoms) - remaining))
    return deleted, tuple(packing), scans


def verify_modulator(atoms, edges, deleted, packing):
    if len(set(deleted)) != len(deleted) or not set(deleted) <= set(atoms):
        return False
    seen = set()
    for triple in packing:
        if len(triple) != 3 or len(set(triple)) != 3 or seen.intersection(triple):
            return False
        if not set(triple) <= set(atoms):
            return False
        if sum(tuple(sorted(pair)) in edges for pair in combinations(triple,2)) != 2:
            return False
        seen.update(triple)
    if seen != set(deleted):
        return False
    obstruction, _ = induced_path(sorted(set(atoms)-set(deleted)), edges)
    return obstruction is None


def conditioned_source(blocks, edges, atoms, deleted, mask):
    selected = {v for i,v in enumerate(deleted) if mask & (1 << i)}
    conflict = next(((a,b) for a,b in sorted(edges) if a in selected and b in selected), None)
    if conflict is not None:
        return None, selected, conflict
    forbidden = set(deleted)
    for a,b in edges:
        if a in selected:
            forbidden.add(b)
        if b in selected:
            forbidden.add(a)
    residual_blocks = []
    eligible = set()
    for block in blocks:
        if selected.intersection(block):
            continue
        residual = tuple(v for v in block if v not in forbidden)
        residual_blocks.append(residual)
        eligible.update(residual)
    residual_edges = tuple((-a,-b) for a,b in sorted(edges) if a in eligible and b in eligible)
    return tuple(residual_blocks) + residual_edges, selected, None


def solve_modulator(formula, max_modulator=None):
    parsed = parse_blocks(formula)
    if parsed is None:
        return ModulatorOutcome('unsupported', reason='Outside disjoint choice/exclusion grammar.')
    f, blocks, edges, atoms = parsed
    deleted, packing, scans = acquire_modulator(atoms, edges)
    cert = {'deleted':list(deleted),'packing':[list(t) for t in packing],'branches':[]}
    operations = {'modulator_size':len(deleted),'disjoint_obstructions':len(packing),
                  'triple_visits':scans,'branch_bound':1 << len(deleted),
                  'branches_visited':0,'matching_leaves':0,'matching_edge_scans':0}
    assert verify_modulator(atoms,edges,deleted,packing)
    if max_modulator is not None and len(deleted) > max_modulator:
        return ModulatorOutcome('unsupported',certificate=cert,operations=operations,
                                reason='Acquired modulator exceeds the declared budget.')
    for mask in range(1 << len(deleted)):
        operations['branches_visited'] += 1
        residual, selected, conflict = conditioned_source(blocks,edges,atoms,deleted,mask)
        if conflict is not None:
            cert['branches'].append({'mask':mask,'kind':'conflict','edge':list(conflict)})
            continue
        operations['matching_leaves'] += 1
        result = solve_matching(residual)
        assert result.status != 'unsupported', 'An induced subgraph of a cluster graph stayed cluster.'
        operations['matching_edge_scans'] += result.operations['matching_edge_scans']
        if result.status == 'sat':
            values = {v:(v in selected or result.values.get(v,False)) for v in atoms}
            assert satisfies(f,values)
            cert['satisfying_mask'] = mask
            cert['matching_certificate'] = result.certificate
            return ModulatorOutcome('sat',values,cert,operations)
        cert['branches'].append({'mask':mask,'kind':'hall','certificate':result.certificate})
    return ModulatorOutcome('unsat',certificate=cert,operations=operations)


def verify_result(formula, result):
    parsed = parse_blocks(formula)
    if parsed is None:
        return result.status == 'unsupported'
    f, blocks, edges, atoms = parsed
    if result.status == 'sat':
        return satisfies(f,result.values)
    if result.status != 'unsat':
        return result.status == 'unsupported'
    cert = result.certificate
    deleted = tuple(cert.get('deleted',[]))
    packing = tuple(tuple(t) for t in cert.get('packing',[]))
    if not verify_modulator(atoms,edges,deleted,packing):
        return False
    branches = cert.get('branches',[])
    if len(branches) != 1 << len(deleted):
        return False
    if {b.get('mask') for b in branches} != set(range(1 << len(deleted))):
        return False
    for branch in branches:
        residual, selected, conflict = conditioned_source(blocks,edges,atoms,deleted,branch['mask'])
        if conflict is not None:
            if branch.get('kind') != 'conflict' or tuple(branch.get('edge',[])) != conflict:
                return False
        else:
            if branch.get('kind') != 'hall':
                return False
            acquired, _ = acquire(residual)
            if acquired is None or read_certificate(acquired,branch.get('certificate',{})).status != 'unsat':
                return False
    return True


def incidence_components(formula):
    """Decompose the FULL source factor incidence, including positive blocks."""
    f = source(formula)
    if any(not clause for clause in f):
        return None
    atoms = sorted({abs(v) for clause in f for v in clause})
    parent = {v:v for v in atoms}
    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    for clause in f:
        first = abs(clause[0])
        for literal in clause[1:]:
            a,b = root(first),root(abs(literal))
            if a != b:
                parent[max(a,b)] = min(a,b)
    buckets = {}
    for clause in f:
        component = root(abs(clause[0]))
        assert all(root(abs(v)) == component for v in clause)
        buckets.setdefault(component,[]).append(clause)
    return tuple(tuple(buckets[c]) for c in sorted(buckets))


def solve_decomposed(formula,max_modulator=None):
    """Exact conjunction composition; branch costs ADD across independent factors."""
    f = source(formula)
    if parse_blocks(f) is None:
        return ModulatorOutcome('unsupported',reason='Outside disjoint choice/exclusion grammar.')
    components = incidence_components(f)
    if components is None:
        return ModulatorOutcome('unsat',certificate={'kind':'empty-clause','index':f.index(())},
                                operations={'component_count':0,'branch_bound':0,'branches_visited':0,
                                            'modulator_size':0,'largest_modulator':0})
    certificate = {'kind':'components','components':[]}
    operations = {'component_count':len(components),'branch_bound':0,'branches_visited':0,
                  'modulator_size':0,'largest_modulator':0,'triple_visits':0,
                  'matching_leaves':0,'matching_edge_scans':0}
    values,unsupported = {},False
    for index,component in enumerate(components):
        result = solve_modulator(component,max_modulator=max_modulator)
        certificate['components'].append({'index':index,'outcome':asdict(result)})
        for key in ('branch_bound','branches_visited','modulator_size','triple_visits',
                    'matching_leaves','matching_edge_scans'):
            operations[key] += result.operations.get(key,0)
        operations['largest_modulator'] = max(operations['largest_modulator'],
                                             result.operations.get('modulator_size',0))
        if result.status == 'unsat':
            certificate['unsat_component'] = index
            return ModulatorOutcome('unsat',certificate=certificate,operations=operations)
        if result.status == 'unsupported':
            unsupported = True
        else:
            assert not set(values).intersection(result.values)
            values.update(result.values)
    if unsupported:
        return ModulatorOutcome('unsupported',certificate=certificate,operations=operations,
                                reason='At least one incidence component exceeds its declared budget.')
    assert satisfies(f,values)
    return ModulatorOutcome('sat',values,certificate,operations)


def verify_decomposed(formula,result):
    f = source(formula)
    if result.status == 'sat':
        return satisfies(f,result.values)
    if result.status == 'unsupported':
        return True
    if result.status != 'unsat':
        return False
    cert = result.certificate
    if cert.get('kind') == 'empty-clause':
        index = cert.get('index')
        return isinstance(index,int) and 0 <= index < len(f) and not f[index]
    if cert.get('kind') != 'components':
        return False
    components = incidence_components(f)
    index = cert.get('unsat_component')
    if components is None or not isinstance(index,int) or not 0 <= index < len(components):
        return False
    candidates = [row for row in cert.get('components',[]) if row.get('index') == index]
    if len(candidates) != 1:
        return False
    try:
        subresult = ModulatorOutcome(**candidates[0]['outcome'])
    except (TypeError,KeyError):
        return False
    return subresult.status == 'unsat' and verify_result(components[index],subresult)
