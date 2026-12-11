"""Exhaustive simulation, complete-CNF, corruption and width-family checks."""
from copy import deepcopy
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import time

from profile_frontier import (State, acquire_frontier, can_replace, verify_frontier,
                              solve_by_frontier, verify_frontier_result, acquire_symbolic)
from profile_dp import acquire_profiles
from test_profile_dp import direct_prefixes
from compiler_frontier import solve_cnf, verify_result
from acquired_matching import satisfies


def main():
    start = time.monotonic()
    trials = source_decisions = simulation_checks = 0
    edges = tuple(combinations(range(1, 5), 2))
    for blocks in (((1, 2, 3, 4),), ((1, 2), (3, 4)), ((1,), (2,), (3,), (4,))):
        for edge_bits in product((False, True), repeat=len(edges)):
            formula = blocks + tuple((-a, -b) for (a, b), yes in zip(edges, edge_bits) if yes)
            for pin_bits in product((False, True), repeat=4):
                pins = tuple(v for v, yes in zip(range(1, 5), pin_bits) if yes)
                automaton = acquire_frontier(formula, pins)
                assert verify_frontier(automaton)
                for i, retained in enumerate(automaton.layers):
                    actual = direct_prefixes(formula, pins, i)
                    assert set(retained) <= set(actual)
                    for state in actual:
                        assert any(can_replace(state, other) for other in retained)
                        simulation_checks += 1
                trials += 1
            interface, _ = acquire_symbolic(formula)
            result = solve_by_frontier(interface)
            assert verify_frontier_result(interface, result)
            expected = any(satisfies(formula, dict(zip(range(1, 5), values)))
                           for values in product((False, True), repeat=4))
            assert (result.status == 'sat') == expected
            source_decisions += 1

    controls = []
    source = ((1, 2), (3, 4), (-1, -2), (-2, -3))
    good = acquire_frontier(source, (1, 2, 3))
    bad = deepcopy(good)
    bad.dominators[0].pop(next(iter(bad.dominators[0])))
    controls.append(bad)
    bad = deepcopy(good)
    bad.layers[-1].clear()
    controls.append(bad)
    bad = deepcopy(good)
    key = next(iter(bad.layers[-1]))
    bad.layers[-1][key] = 7
    controls.append(bad)
    bad = deepcopy(good)
    key = next(iter(bad.dominators[0]))
    bad.dominators[0][key] = State(999, 0, 0)
    controls.append(bad)
    bad = deepcopy(good)
    bad.formula += ((-1, -3),)
    controls.append(bad)
    bad = deepcopy(good)
    bad.layers = bad.layers[:-1]
    controls.append(bad)
    assert all(not verify_frontier(x) for x in controls)

    # The reader requires every retained terminal rejection for UNSAT.
    unsat = ((1,), (2,), (-1, -2))
    interface, _ = acquire_symbolic(unsat)
    result = solve_by_frontier(interface)
    assert result.status == 'unsat' and verify_frontier_result(interface, result)
    broken = deepcopy(result)
    broken.certificate['outcomes'] = ()
    assert not verify_frontier_result(interface, broken)

    translated = {'sources': 0, 'sat': 0, 'unsat': 0}
    literals = (1, -1, 2, -2)
    clauses = [()] + [(lit,) for lit in literals] + list(combinations(literals, 2))
    formulas = [()]
    for length in range(1, 4):
        formulas.extend(combinations(clauses, length))
    for formula in formulas:
        result = solve_cnf(formula)
        assert verify_result(formula, result)
        expected = any(satisfies(formula, {1: a, 2: b}) for a, b in product((False, True), repeat=2))
        assert (result.status == 'sat') == expected
        translated['sources'] += 1
        translated[result.status] += 1

    rows = []
    for m in (1, 2, 4, 8, 16, 32, 64, 128):
        formula = tuple((3*j+1, 3*j+2, 3*j+3, 3*m+j+1) for j in range(m)) + tuple(
            (-a, -a-1) for a in range(1, 3*m))
        interface, _ = acquire_symbolic(formula)
        assert len(interface.deleted) == 3*m
        full_count = None
        if m <= 8:
            full_count = len(acquire_profiles(formula, interface.deleted).layers[-1])
            assert full_count == 2**m
        result = solve_by_frontier(interface)
        assert result.status == 'sat' and verify_frontier_result(interface, result)
        assert result.operations['maximum_width'] == 2
        assert result.operations['retained_states'] == 4*m+1
        assert result.operations['transitions'] == 7*m
        assert result.operations['matching_calls'] == 1
        rows.append({'m': m, 'full_profiles_if_enumerated': str(2**m),
                     'enumerated_for_check': full_count, **result.operations})
    here = Path(__file__).parent
    receipt = {'status': 'PASS', 'frontier_acquisitions': trials,
               'source_decisions': source_decisions, 'prefix_simulations_checked': simulation_checks,
               'mutations_rejected': len(controls)+1, 'translated_CNF': translated,
               'connected_cover_family': rows,
               'seconds': round(time.monotonic()-start, 3),
               'source_sha256': {name: hashlib.sha256((here/name).read_bytes()).hexdigest()
                                 for name in ('profile_frontier.py', 'profile_dp.py', 'compiler_frontier.py')},
               'scope': 'Exact finite reference checks; the all-m width proof is written separately. '
                        'Dominance preserves existence and exterior goals, not counts. '
                        'Recorded events do not include every bit-machine operation.'}
    (here/'profile_frontier_checks.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps({key: receipt[key] for key in ('status', 'frontier_acquisitions',
                     'prefix_simulations_checked', 'translated_CNF', 'seconds')}))

if __name__ == '__main__':
    main()
