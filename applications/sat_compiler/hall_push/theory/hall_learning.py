"""Source-checked Hall-cube learning with an explicit parameter DPLL engine.

Every learned clause is independently justified by a deficient source cut and
an actual pin hitting set. DPLL is implemented here, including its full UNSAT
tree reader and work counters; parameter search is not a free SAT oracle.
No polynomial bound on the learned-clause count or total DPLL work is asserted.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
from pathlib import Path
import sys
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'matching_extension' / 'theory'))
from symbolic_matching import (SymbolicMatching, acquire_symbolic, realize,
                               verify_evaluation, verify_interface)
from acquired_matching import satisfies


@dataclass(frozen=True)
class HallCube:
    demands: tuple[int, ...]
    resources: tuple[int, ...]
    blockers: tuple[int, ...]
    clause: tuple[int, ...]
    # Each retained blocker has an actual candidate for which it is the only
    # retained blocker. This certifies inclusion-minimality, not minimum size.
    private_witnesses: tuple[tuple[int, int], ...] = ()


@dataclass
class LazyResult:
    status: str
    values: dict[int, bool] = field(default_factory=dict)
    certificate: dict[str, Any] = field(default_factory=dict)
    operations: dict[str, int] = field(default_factory=dict)
    reason: str = ''


def cut_data(interface, demands, resources):
    u, r = set(demands), set(resources)
    positive = tuple(sorted({v for i in u for v in interface.demand_inputs[i]}))
    candidates = tuple(v for i, j, cell in interface.cells
                       if i in u and j not in r for v in cell)
    return positive, candidates


def minimal_hitting_set(interface, candidates, selected):
    """Greedy deletion with linear incidence visits after source-list setup.

    Counts only decrease. A blocker kept because a candidate has one remaining
    hit retains that private witness throughout subsequent deletions.
    Canonical ordering also costs O(k log k); incidence visits are selected
    events, not a complete machine-clock count.
    """
    blockers = dict(interface.blocker_inputs)
    kept = set(selected)
    counts, reverse = {}, {s: [] for s in kept}
    visits = 0
    for v in candidates:
        counts[v] = 0
        for s in blockers[v]:
            visits += 1
            if s in kept:
                counts[v] += 1
                reverse[s].append(v)
        if not counts[v]:
            raise ValueError('The proposed selected pins do not cover this cut candidate.')
    witnesses = {}
    for s in sorted(selected):
        protected = None
        for v in reverse[s]:
            visits += 1
            if counts[v] == 1:
                protected = v
                break
        if protected is not None:
            witnesses[s] = protected
            continue
        kept.remove(s)
        for v in reverse[s]:
            visits += 1
            counts[v] -= 1
    return (tuple(sorted(kept)), tuple((s, witnesses[s]) for s in sorted(kept)), visits)


def verify_cube(interface: SymbolicMatching, cube: HallCube, *, check_interface=True):
    """Read the certificate against *every actual candidate* outside the cut."""
    if check_interface and not verify_interface(interface):
        return False
    if not isinstance(cube, HallCube):
        return False
    if any(not isinstance(items, tuple) or any(type(v) is not int for v in items)
           for items in (cube.demands, cube.resources, cube.blockers, cube.clause)):
        return False
    if (not isinstance(cube.private_witnesses, tuple)
            or any(not isinstance(pair, tuple) or len(pair) != 2
                   or any(type(v) is not int for v in pair)
                   for pair in cube.private_witnesses)):
        return False
    u, r, b = cube.demands, cube.resources, cube.blockers
    if (len(set(u)) != len(u) or len(set(r)) != len(r) or len(set(b)) != len(b)
            or any(type(i) is not int or not 0 <= i < len(interface.blocks) for i in u)
            or any(type(j) is not int or not 0 <= j < len(interface.resources) for j in r)
            or not set(b) <= set(interface.deleted) or len(r) >= len(u)):
        return False
    positive, candidates = cut_data(interface, u, r)
    if set(positive).intersection(b):
        return False  # A currently falsified learning clause cannot be tautological.
    if cube.clause != positive + tuple(-s for s in sorted(b)):
        return False
    blockers = dict(interface.blocker_inputs)
    if any(not set(blockers[v]).intersection(b) for v in candidates):
        return False
    witnesses = dict(cube.private_witnesses)
    if len(witnesses) != len(cube.private_witnesses) or set(witnesses) != set(b):
        return False
    if any(v not in candidates or set(blockers[v]).intersection(b) != {s}
           for s, v in witnesses.items()):
        return False
    return True


def learn_from_hall(interface, outcome):
    if outcome.status != 'unsat' or not verify_evaluation(interface, outcome):
        raise ValueError('Expected a checked fixed-parameter rejection.')
    if outcome.certificate.get('kind') != 'conditional-matching':
        raise ValueError('Internal pin conflicts are already explicit parameter clauses.')
    r = realize(interface, outcome.alpha)
    hall = outcome.certificate['backend']
    if hall.get('kind') != 'hall':
        raise ValueError('Expected an actual Hall deficit.')
    demands = tuple(sorted(r.demanded_blocks[i] for i in hall['demand']))
    resources = tuple(sorted({j for i, j, _ in r.cell_witnesses if i in demands}))
    positive, candidates = cut_data(interface, demands, resources)
    selected = {s for s, value in outcome.alpha.items() if value}
    blockers, witnesses, visits = minimal_hitting_set(interface, candidates, selected)
    cube = HallCube(demands, resources, blockers,
                    positive + tuple(-s for s in blockers), witnesses)
    assert verify_cube(interface, cube, check_interface=False)
    assert not any(outcome.alpha[abs(lit)] == (lit > 0) for lit in cube.clause)
    return cube, {'hitting_incidence_visits': visits,
                  'cut_candidate_count': len(candidates),
                  'cube_fixed_parameters': len(cube.clause),
                  'cube_dimension': len(interface.deleted)-len(cube.clause)}


def clause_state(clause, partial, counter=None):
    """Return None for satisfied, otherwise the distinct unassigned literals."""
    pending, seen = [], set()
    for literal in clause:
        if counter is not None:
            counter['literal_reads'] += 1
        value = partial.get(abs(literal))
        if value is None:
            if literal not in seen:
                pending.append(literal)
                seen.add(literal)
        elif value == (literal > 0):
            return None
    return tuple(pending)


def parameter_dpll(clauses, parameters, *, max_nodes=None):
    """Actual finite parameter search, returning a model or an UNSAT proof tree.

    The input here consists of normalized source-conflict/Hall clauses. A proof
    leaf identifies a falsified clause; a unit node records its actual forcing
    clause; a split node contains both Boolean subproofs. Missing branches do
    not certify UNSAT. Every child step assigns a previously unset pin. Explicit
    traversal stacks avoid Python's recursion-depth limit on long unit chains.
    """
    clauses = tuple(tuple(clause) for clause in clauses)
    parameters = tuple(parameters)
    if any(type(v) is not int or v <= 0 for v in parameters) or len(set(parameters)) != len(parameters):
        raise ValueError('Parameter identifiers must be distinct positive integers.')
    parameter_set = set(parameters)
    if any(type(literal) is not int or literal == 0 or abs(literal) not in parameter_set
           for clause in clauses for literal in clause):
        raise ValueError('Every clause literal must name an actual parameter.')
    counters = {'search_nodes': 0, 'literal_reads': 0, 'unit_steps': 0,
                'splits': 0, 'assignment_entries_copied': 0}

    def child(partial, variable, value):
        counters['assignment_entries_copied'] += len(partial)+1
        return partial | {variable: value}

    stack = [('visit', {})]
    completed_proof = None
    while stack:
        task = stack.pop()
        if task[0] == 'finish_unit':
            _, literal, index = task
            completed_proof = {'kind': 'unit', 'literal': literal,
                               'reason': index, 'child': completed_proof}
            continue
        if task[0] == 'after_false':
            _, variable, partial = task
            stack.append(('finish_split', variable, completed_proof))
            stack.append(('visit', child(partial, variable, True)))
            continue
        if task[0] == 'finish_split':
            _, variable, left_proof = task
            completed_proof = {'kind': 'split', 'variable': variable,
                               'false': left_proof, 'true': completed_proof}
            continue
        _, partial = task
        if max_nodes is not None and counters['search_nodes'] >= max_nodes:
            return 'unsupported', None, None, counters
        counters['search_nodes'] += 1
        unit = None
        unresolved = []
        conflict = None
        for index, clause in enumerate(clauses):
            pending = clause_state(clause, partial, counters)
            if pending == ():
                conflict = index
                break
            if pending is not None:
                unresolved.append(pending)
                if len(pending) == 1 and unit is None:
                    unit = index, pending[0]
        if conflict is not None:
            completed_proof = {'kind': 'leaf', 'clause': conflict}
            continue
        if not unresolved:
            return 'sat', {v: partial.get(v, False) for v in parameters}, None, counters
        if unit is not None:
            index, literal = unit
            counters['unit_steps'] += 1
            stack.append(('finish_unit', literal, index))
            stack.append(('visit', child(partial, abs(literal), literal > 0)))
            continue
        variable = abs(min(unresolved, key=len)[0])
        counters['splits'] += 1
        stack.append(('after_false', variable, partial))
        stack.append(('visit', child(partial, variable, False)))
    return 'unsat', None, completed_proof, counters


def read_parameter_refutation(clauses, parameters, proof):
    """Check the complete finite UNSAT tree; no SAT search is called here."""
    clauses, parameters = tuple(map(tuple, clauses)), set(parameters)
    visits = {'proof_nodes': 0, 'literal_reads': 0}

    stack = [(proof, {})]
    while stack:
        node, partial = stack.pop()
        visits['proof_nodes'] += 1
        if not isinstance(node, dict):
            return False, visits
        kind = node.get('kind')
        if kind in ('leaf', 'unit'):
            index = node.get('clause' if kind == 'leaf' else 'reason')
            if type(index) is not int or not 0 <= index < len(clauses):
                return False, visits
            pending = clause_state(clauses[index], partial, visits)
            if kind == 'leaf':
                if pending != ():
                    return False, visits
                continue
            literal = node.get('literal')
            if type(literal) is not int or pending != (literal,):
                return False, visits
            variable = abs(literal)
            if variable not in parameters or variable in partial:
                return False, visits
            stack.append((node.get('child'), partial | {variable: literal > 0}))
            continue
        if kind == 'split':
            variable = node.get('variable')
            if type(variable) is not int or variable not in parameters or variable in partial:
                return False, visits
            stack.append((node.get('true'), partial | {variable: True}))
            stack.append((node.get('false'), partial | {variable: False}))
            continue
        return False, visits
    return True, visits


def cube_from_dict(data):
    return HallCube(tuple(data['demands']), tuple(data['resources']), tuple(data['blockers']),
                    tuple(data['clause']), tuple(map(tuple, data.get('private_witnesses', ()))))


def solve_lazy(formula, *, max_matching_queries=None, max_parameter_nodes=None):
    """Lazy, proof-producing refinement; both matching and DPLL work are charged."""
    interface, reason = acquire_symbolic(formula)
    if interface is None:
        return LazyResult('unsupported', reason=reason)
    clauses = [(-a, -b) for a, b in interface.safety_inputs]
    cubes, queried = [], set()
    operations = {'parameters': len(interface.deleted), 'parameter_space_size': 1 << len(interface.deleted),
                  'acquisition_triple_visits': interface.acquisition_triple_visits,
                  'matching_queries': 0, 'matching_edge_scans': 0, 'learned_hall_cuts': 0,
                  'parameter_solver_calls': 0, 'parameter_search_nodes': 0,
                  'parameter_literal_reads': 0, 'parameter_unit_steps': 0,
                  'parameter_splits': 0, 'parameter_assignment_entries_copied': 0,
                  'hitting_incidence_visits': 0, 'largest_rejected_cube_dimension': 0}
    while True:
        remaining = (None if max_parameter_nodes is None else
                     max_parameter_nodes-operations['parameter_search_nodes'])
        status, alpha, proof, counts = parameter_dpll(clauses, interface.deleted, max_nodes=remaining)
        operations['parameter_solver_calls'] += 1
        for key, value in counts.items():
            operations['parameter_'+key] += value
        certificate = {'deleted': list(interface.deleted), 'hall_cubes': [asdict(c) for c in cubes]}
        if status == 'unsupported':
            return LazyResult('unsupported', certificate=certificate, operations=operations,
                              reason='The declared parameter-search node budget was reached.')
        if status == 'unsat':
            valid, reads = read_parameter_refutation(clauses, interface.deleted, proof)
            assert valid
            certificate['refutation'] = proof
            operations.update({'final_refutation_nodes': reads['proof_nodes'],
                               'final_refutation_literal_reads': reads['literal_reads']})
            return LazyResult('unsat', certificate=certificate, operations=operations)
        if max_matching_queries is not None and operations['matching_queries'] >= max_matching_queries:
            return LazyResult('unsupported', certificate=certificate, operations=operations,
                              reason='The declared matching-query budget was reached.')
        key = tuple(alpha[v] for v in interface.deleted)
        assert key not in queried, 'A sound learned clause must exclude its rejected parameter.'
        queried.add(key)
        outcome = interface.evaluate(alpha)
        assert verify_evaluation(interface, outcome)
        operations['matching_queries'] += 1
        operations['matching_edge_scans'] += outcome.operations['matching_edge_scans']
        if outcome.status == 'sat':
            certificate['alpha'] = alpha
            certificate['matching'] = outcome.certificate
            return LazyResult('sat', outcome.values, certificate, operations)
        cube, learning = learn_from_hall(interface, outcome)
        assert cube.clause not in clauses
        cubes.append(cube)
        clauses.append(cube.clause)
        operations['learned_hall_cuts'] += 1
        operations['hitting_incidence_visits'] += learning['hitting_incidence_visits']
        operations['largest_rejected_cube_dimension'] = max(
            operations['largest_rejected_cube_dimension'], learning['cube_dimension'])


def verify_lazy(formula, result):
    """Source-bound answer verification, including every UNSAT search-tree branch."""
    interface, _ = acquire_symbolic(formula)
    if interface is None:
        return result.status == 'unsupported'
    if result.status == 'unsupported':
        return True
    if result.status == 'sat':
        return (isinstance(result.values, dict)
                and all(type(v) is bool for v in result.values.values())
                and satisfies(interface.formula, result.values))
    if (result.status != 'unsat' or not isinstance(result.certificate, dict)
            or result.certificate.get('deleted') != list(interface.deleted)):
        return False
    try:
        cubes = [cube_from_dict(data) for data in result.certificate['hall_cubes']]
    except (KeyError, TypeError, ValueError):
        return False
    if any(not verify_cube(interface, cube, check_interface=False) for cube in cubes):
        return False
    clauses = [(-a, -b) for a, b in interface.safety_inputs] + [c.clause for c in cubes]
    valid, _ = read_parameter_refutation(clauses, interface.deleted, result.certificate.get('refutation'))
    return valid
