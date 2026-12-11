"""Acquire an existence-preserving frontier under checked profile simulation.

This intentionally has no multiplicity field. A dominated state can be replaced
for satisfiability and exterior goals; this operation does not preserve counts.
Every pruned state has a retained dominating state in the certificate.
"""
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Any

from profile_dp import (State, source_masks, transitions, verify_interface,
                        verify_evaluation, acquire_symbolic)


def can_replace(first, second):
    return (first.covered & ~second.covered == 0
            and second.future_blocked & ~first.future_blocked == 0
            and second.outside_blocked & ~first.outside_blocked == 0)


@dataclass
class FrontierAutomaton:
    formula: tuple[tuple[int, ...], ...]
    pins: tuple[int, ...]
    outside: tuple[int, ...]
    layers: tuple[dict[State, int], ...]
    dominators: tuple[dict[State, State], ...]
    operations: dict[str, int] = field(default_factory=dict)


@dataclass
class FrontierResult:
    status: str
    values: dict[int, bool] = field(default_factory=dict)
    certificate: dict[str, Any] = field(default_factory=dict)
    operations: dict[str, int] = field(default_factory=dict)


def candidate_successors(layer, i, count, covered, neighbors, exterior):
    candidates = {}
    number = 0
    for state, representative in layer.items():
        for take, target in transitions(state, i, count, covered, neighbors, exterior):
            number += 1
            candidates.setdefault(target, representative | ((1 << i) if take else 0))
    return candidates, number


def acquire_frontier(formula, pins):
    f, pins, outside, covered, neighbors, exterior = source_masks(formula, pins)
    layer = {State(0, 0, 0): 0}
    layers, maps = [layer], []
    ops = {'retained_states': 1, 'transitions': 0, 'candidate_states': 0,
           'dominance_comparisons': 0, 'maximum_width': 1, 'pins': len(pins)}
    for i in range(len(pins)):
        candidates, number = candidate_successors(layer, i, len(pins), covered, neighbors, exterior)
        ops['transitions'] += number
        ops['candidate_states'] += len(candidates)
        kept = {}
        for state, representative in candidates.items():
            replaceable = False
            for other in candidates:
                if state != other:
                    ops['dominance_comparisons'] += 1
                    if can_replace(state, other):
                        replaceable = True
                        break
            if not replaceable:
                kept[state] = representative
        mapping = {}
        for state in candidates:
            for other in kept:
                ops['dominance_comparisons'] += 1
                if can_replace(state, other):
                    mapping[state] = other
                    break
            if state not in mapping:
                raise AssertionError('A finite partial order must have a dominating maximal element.')
        layer = kept
        layers.append(layer)
        maps.append(mapping)
        ops['retained_states'] += len(layer)
        ops['maximum_width'] = max(ops['maximum_width'], len(layer))
    return FrontierAutomaton(f, pins, outside, tuple(layers), tuple(maps), ops)


def verify_frontier(automaton):
    try:
        if not isinstance(automaton, FrontierAutomaton):
            return False
        f, pins, outside, covered, neighbors, exterior = source_masks(automaton.formula, automaton.pins)
        if (f != automaton.formula or outside != automaton.outside or
                len(automaton.layers) != len(pins)+1 or
                len(automaton.dominators) != len(pins) or
                automaton.layers[0] != {State(0, 0, 0): 0}):
            return False
        for i in range(len(pins)):
            candidates, _ = candidate_successors(automaton.layers[i], i, len(pins), covered, neighbors, exterior)
            following, mapping = automaton.layers[i+1], automaton.dominators[i]
            if (not isinstance(following, dict) or not isinstance(mapping, dict)
                    or set(mapping) != set(candidates) or not set(following) <= set(candidates)):
                return False
            if any(type(rep) is not int or rep != candidates[state] for state, rep in following.items()):
                return False
            if any(target not in following or not can_replace(state, target) for state, target in mapping.items()):
                return False
        return True
    except (TypeError, ValueError, AttributeError, KeyError, IndexError):
        return False


def representative_assignment(automaton, state):
    representative = automaton.layers[-1][state]
    return {v: bool(representative & (1 << i)) for i, v in enumerate(automaton.pins)}


def solve_by_frontier(interface):
    if not verify_interface(interface):
        raise ValueError('The conditional matching interface did not match its source.')
    automaton = acquire_frontier(interface.formula, interface.deleted)
    outcomes = []
    for state in automaton.layers[-1]:
        outcome = interface.evaluate(representative_assignment(automaton, state))
        outcomes.append((state, outcome))
        if outcome.status == 'sat':
            return FrontierResult('sat', outcome.values,
                {'automaton': automaton, 'outcomes': tuple(outcomes)},
                dict(automaton.operations, matching_calls=len(outcomes)))
        if outcome.status != 'unsat':
            raise ValueError('Expected a complete fixed-pin matching evaluation.')
    return FrontierResult('unsat', {}, {'automaton': automaton, 'outcomes': tuple(outcomes)},
                          dict(automaton.operations, matching_calls=len(outcomes)))


def verify_frontier_result(interface, result):
    try:
        if not verify_interface(interface) or result.status not in ('sat', 'unsat'):
            return False
        automaton = result.certificate['automaton']
        if (automaton.formula != interface.formula or automaton.pins != interface.deleted
                or not verify_frontier(automaton)):
            return False
        seen = set()
        for state, outcome in result.certificate['outcomes']:
            if state not in automaton.layers[-1] or state in seen:
                return False
            seen.add(state)
            if outcome.alpha != representative_assignment(automaton, state) or not verify_evaluation(interface, outcome):
                return False
            if outcome.status == 'sat':
                return result.status == 'sat' and result.values == outcome.values
            if outcome.status != 'unsat':
                return False
        return result.status == 'unsat' and seen == set(automaton.layers[-1])
    except (TypeError, ValueError, AttributeError, KeyError, IndexError):
        return False


def solve_source(formula):
    interface, reason = acquire_symbolic(formula)
    if interface is None:
        return FrontierResult('unsupported', certificate={'reason': reason})
    return solve_by_frontier(interface)
