"""Independent finite checks of profile acquisition, weights, and coverage."""
from collections import Counter
from copy import deepcopy
from dataclasses import replace
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import time

from profile_dp import (State, Weight, acquire_profiles, verify_profiles,
                        solve_by_profiles, verify_profile_result,
                        acquire_symbolic, parse_blocks)
from acquired_matching import satisfies


def direct_prefixes(formula, pins, i):
    _, blocks, edges, atoms = parse_blocks(formula)
    outside = tuple(v for v in atoms if v not in pins)
    counts = Counter()
    for choices in product((False, True), repeat=i):
        selected = {pins[j] for j in range(i) if choices[j]}
        if any(a in selected and b in selected for a, b in edges):
            continue
        neighbors = {b for a, b in edges if a in selected} | {a for a, b in edges if b in selected}
        state = State(sum(1 << j for j, block in enumerate(blocks) if selected.intersection(block)),
                      sum(1 << j for j, v in enumerate(pins) if j >= i and v in neighbors),
                      sum(1 << j for j, v in enumerate(outside) if v in neighbors))
        counts[state] += 1
    return counts


def main():
    start = time.monotonic()
    sources = weighted = layers = solved = 0
    all_edges = tuple(combinations(range(1, 5), 2))
    for blocks in (((1, 2, 3, 4),), ((1, 2), (3, 4)), ((1,), (2,), (3,), (4,))):
        for edge_bits in product((False, True), repeat=len(all_edges)):
            edges = tuple((-a, -b) for (a, b), take in zip(all_edges, edge_bits) if take)
            formula = blocks + edges
            sources += 1
            raw_count = sum(satisfies(formula, dict(zip(range(1, 5), values)))
                            for values in product((False, True), repeat=4))
            for pin_bits in product((False, True), repeat=4):
                pins = tuple(v for v, yes in zip(range(1, 5), pin_bits) if yes)
                automaton = acquire_profiles(formula, pins)
                assert verify_profiles(automaton)
                for i, layer in enumerate(automaton.layers):
                    assert {state: value.count for state, value in layer.items()} == direct_prefixes(formula, pins, i)
                    layers += 1
                total = 0
                for state, value in automaton.layers[-1].items():
                    fixed = {v: bool(value.representative & (1 << j)) for j, v in enumerate(pins)}
                    extensions = sum(satisfies(formula, fixed | dict(zip(automaton.outside, values)))
                                     for values in product((False, True), repeat=len(automaton.outside)))
                    total += value.count * extensions
                assert total == raw_count
                weighted += 1
            interface, reason = acquire_symbolic(formula)
            assert interface is not None, reason
            result = solve_by_profiles(interface)
            assert verify_profile_result(interface, result)
            assert (result.status == 'sat') == (raw_count > 0)
            solved += 1
    # Empty source, empty positive block, no pins and unowned exterior atoms.
    for formula in ((), ((),), ((1,), (-1, -2)), ((1, 2), (-2, -3), (-3, -4))):
        parsed = parse_blocks(formula)
        atoms = parsed[-1]
        for pins in ((), atoms):
            automaton = acquire_profiles(formula, pins)
            assert verify_profiles(automaton)
            for i, layer in enumerate(automaton.layers):
                assert {state: value.count for state, value in layer.items()} == direct_prefixes(formula, pins, i)

    bad = []
    formula = ((1, 2), (3, 4), (-1, -2), (-2, -3))
    good = acquire_profiles(formula, (1, 2, 3))
    changed = deepcopy(good)
    state = next(iter(changed.layers[-1]))
    old = changed.layers[-1][state]
    changed.layers[-1][state] = Weight(old.count+1, old.representative)
    bad.append(changed)
    changed = deepcopy(good)
    del changed.layers[-1][next(iter(changed.layers[-1]))]
    bad.append(changed)
    changed = deepcopy(good)
    changed.layers[-1][State(1, 0, 0)] = Weight(1, 7)
    bad.append(changed)
    changed = deepcopy(good)
    changed.formula += ((-1, -3),)
    bad.append(changed)
    changed = deepcopy(good)
    changed.layers = changed.layers[:-1]
    bad.append(changed)
    changed = deepcopy(good)
    changed.layers[-1][State(1, 0, 0)] = Weight(True, 1)
    bad.append(changed)
    changed = deepcopy(good)
    changed.layers = changed.layers[:-1] + (None,)
    bad.append(changed)
    assert all(not verify_profiles(value) for value in bad)

    # Completed profiles agree, but a future extension distinguishes them.
    first = {1}
    second = {2}
    assert direct_prefixes(formula, (1, 2, 3), 2)[State(1, 0, 0)] == 1
    assert direct_prefixes(formula, (1, 2, 3), 2)[State(1, 4, 0)] == 1
    edges = {(1, 2), (2, 3)}
    assert not any(a in first | {3} and b in first | {3} for a, b in edges)
    assert any(a in second | {3} and b in second | {3} for a, b in edges)

    rows = []
    for m in (1, 2, 4, 8, 16, 32, 64, 128):
        formula = (tuple(range(1, 3*m+1)),) + tuple(
            edge for j in range(m) for edge in ((-(3*j+1), -(3*j+2)), (-(3*j+2), -(3*j+3))))
        interface, reason = acquire_symbolic(formula)
        assert interface is not None and len(interface.deleted) == 3*m, reason
        automaton = acquire_profiles(formula, interface.deleted)
        assert verify_profiles(automaton)
        terminal = automaton.layers[-1]
        assert set(terminal) == {State(0, 0, 0), State(1, 0, 0)}
        assert terminal[State(0, 0, 0)].count == 1
        assert terminal[State(1, 0, 0)].count == 5**m-1
        result = solve_by_profiles(interface)
        assert result.status == 'sat' and verify_profile_result(interface, result)
        rows.append({'m': m, **automaton.operations, 'terminal_profiles': len(terminal),
                     'safe_pin_sets': str(5**m), 'source_models': str(5**m-1),
                     'matching_calls': result.operations['matching_calls']})
    receipt = {'status': 'PASS', 'sources': sources, 'weighted_acquisitions': weighted,
               'prefix_layers_compared': layers, 'complete_source_decisions': solved,
               'recurrence_mutations_rejected': len(bad),
               'prefix_closure_counterexample': 'PASS', 'connected_block_family': rows,
               'seconds': round(time.monotonic()-start, 3),
               'source_sha256': hashlib.sha256(Path(__file__).with_name('profile_dp.py').read_bytes()).hexdigest(),
               'scope': 'Finite exact reference checks. State and transition counts are selected events; all retained states, bit storage, acquisition and checking work remain charged. No universal polynomial state bound.'}
    Path(__file__).with_name('profile_dp_checks.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps({key: receipt[key] for key in ('status', 'sources', 'weighted_acquisitions',
                                                  'prefix_layers_compared', 'seconds')}))

if __name__ == '__main__':
    main()
