"""Acquire exact weighted pin profiles through a checked finite state graph.

The remaining-pin conflict mask is essential: terminal observation equivalence
alone is not a congruence for extending a partial pin choice. Every retained
state/transition and count bit is charged. No polynomial state bound is assumed.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import sys
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'matching_extension/theory'))
from modulator import parse_blocks
from symbolic_matching import acquire_symbolic, verify_interface, verify_evaluation


@dataclass(frozen=True, order=True)
class State:
    covered: int
    future_blocked: int
    outside_blocked: int


@dataclass(frozen=True)
class Weight:
    count: int
    representative: int


@dataclass
class ProfileAutomaton:
    formula: tuple[tuple[int, ...], ...]
    pins: tuple[int, ...]
    outside: tuple[int, ...]
    layers: tuple[dict[State, Weight], ...]
    operations: dict[str, int] = field(default_factory=dict)


@dataclass
class ProfileResult:
    status: str
    values: dict[int, bool] = field(default_factory=dict)
    certificate: dict[str, Any] = field(default_factory=dict)
    operations: dict[str, int] = field(default_factory=dict)


def source_masks(formula, pins):
    parsed = parse_blocks(formula)
    if parsed is None:
        raise ValueError('Expected disjoint positive blocks and loopless negative edges.')
    f, blocks, edges, atoms = parsed
    pins = tuple(pins)
    if (any(type(v) is not int for v in pins) or len(set(pins)) != len(pins)
            or tuple(sorted(pins)) != pins or not set(pins) <= set(atoms)):
        raise ValueError('Pins must be distinct sorted source atoms.')
    pindex = {v: i for i, v in enumerate(pins)}
    outside = tuple(v for v in atoms if v not in pindex)
    oindex = {v: i for i, v in enumerate(outside)}
    covered = [0] * len(pins)
    neighbors = [0] * len(pins)
    exterior = [0] * len(pins)
    for i, block in enumerate(blocks):
        for v in block:
            if v in pindex:
                covered[pindex[v]] |= 1 << i
    for a, b in edges:
        for v, w in ((a, b), (b, a)):
            if v in pindex:
                if w in pindex:
                    neighbors[pindex[v]] |= 1 << pindex[w]
                else:
                    exterior[pindex[v]] |= 1 << oindex[w]
    return f, pins, outside, covered, neighbors, exterior


def transitions(state, index, count, covered, neighbors, exterior):
    remaining = ((1 << count)-1) ^ ((1 << (index+1))-1)
    yield False, State(state.covered, state.future_blocked & remaining, state.outside_blocked)
    if not state.future_blocked & (1 << index):
        yield True, State(state.covered | covered[index],
                          (state.future_blocked | neighbors[index]) & remaining,
                          state.outside_blocked | exterior[index])


def acquire_profiles(formula, pins):
    f, pins, outside, covered, neighbors, exterior = source_masks(formula, pins)
    layer = {State(0, 0, 0): Weight(1, 0)}
    layers = [layer]
    ops = {'retained_states': 1, 'transitions': 0, 'count_additions': 0,
           'maximum_width': 1, 'maximum_count_bits': 1, 'pins': len(pins)}
    for i in range(len(pins)):
        following = {}
        for state, weight in layer.items():
            for take, target in transitions(state, i, len(pins), covered, neighbors, exterior):
                ops['transitions'] += 1
                representative = weight.representative | ((1 << i) if take else 0)
                if target in following:
                    old = following[target]
                    following[target] = Weight(old.count + weight.count, old.representative)
                    ops['count_additions'] += 1
                else:
                    following[target] = Weight(weight.count, representative)
                ops['maximum_count_bits'] = max(ops['maximum_count_bits'], following[target].count.bit_length())
        layer = following
        layers.append(layer)
        ops['retained_states'] += len(layer)
        ops['maximum_width'] = max(ops['maximum_width'], len(layer))
    return ProfileAutomaton(f, pins, outside, tuple(layers), ops)


def verify_profiles(automaton):
    """Check the complete layered recurrence and each retained actual prefix.

    Counts are checked by replaying transitions, without enumerating pin sets.
    A stored representative may be any actual safe prefix in its state.
    """
    try:
        if not isinstance(automaton, ProfileAutomaton):
            return False
        f, pins, outside, covered, neighbors, exterior = source_masks(automaton.formula, automaton.pins)
        if (f != automaton.formula or outside != automaton.outside or
                len(automaton.layers) != len(pins)+1 or
                automaton.layers[0] != {State(0, 0, 0): Weight(1, 0)}):
            return False
        for i, layer in enumerate(automaton.layers):
            if not isinstance(layer, dict):
                return False
            for state, weight in layer.items():
                if not isinstance(state, State) or not isinstance(weight, Weight):
                    return False
                if (any(type(x) is not int or x < 0 for x in
                        (state.covered, state.future_blocked, state.outside_blocked, weight.representative))
                        or type(weight.count) is not int or not 1 <= weight.count <= 1 << i
                        or weight.representative >= 1 << i):
                    return False
                actual = State(0, 0, 0)
                for j in range(i):
                    take = bool(weight.representative & (1 << j))
                    options = dict(transitions(actual, j, len(pins), covered, neighbors, exterior))
                    if take not in options:
                        return False
                    actual = options[take]
                if actual != state:
                    return False
            if i == len(pins):
                continue
            expected = {}
            for state, weight in layer.items():
                for _, target in transitions(state, i, len(pins), covered, neighbors, exterior):
                    expected[target] = expected.get(target, 0) + weight.count
            actual_counts = {state: weight.count for state, weight in automaton.layers[i+1].items()}
            if expected != actual_counts:
                return False
        return True
    except (TypeError, ValueError, AttributeError, KeyError, IndexError):
        return False


def representative_assignment(automaton, state):
    representative = automaton.layers[-1][state].representative
    return {v: bool(representative & (1 << i)) for i, v in enumerate(automaton.pins)}


def solve_by_profiles(interface):
    if not verify_interface(interface):
        raise ValueError('The conditional matching interface did not match its source.')
    automaton = acquire_profiles(interface.formula, interface.deleted)
    outcomes = []
    for state in automaton.layers[-1]:
        alpha = representative_assignment(automaton, state)
        outcome = interface.evaluate(alpha)
        outcomes.append((state, outcome))
        if outcome.status == 'sat':
            return ProfileResult('sat', outcome.values,
                {'automaton': automaton, 'outcomes': tuple(outcomes)},
                dict(automaton.operations, matching_calls=len(outcomes)))
        if outcome.status != 'unsat':
            raise ValueError('A valid fixed-parameter evaluation must decide its residual.')
    return ProfileResult('unsat', {}, {'automaton': automaton, 'outcomes': tuple(outcomes)},
                         dict(automaton.operations, matching_calls=len(outcomes)))


def verify_profile_result(interface, result):
    try:
        if not verify_interface(interface) or result.status not in ('sat', 'unsat'):
            return False
        automaton = result.certificate['automaton']
        if (automaton.formula != interface.formula or automaton.pins != interface.deleted
                or not verify_profiles(automaton)):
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
        return ProfileResult('unsupported', certificate={'reason': reason})
    return solve_by_profiles(interface)
