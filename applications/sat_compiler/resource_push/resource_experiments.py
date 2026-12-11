"""Bounded representation experiments, including an actual no-pure residual.

Raw frontier acquisition is intentionally measured separately from the cheap
positive matching probe.  The adversarial frontier is never acquired above
m=2; larger rows check source coordinates and actual models only.  One earlier
m=3 diagnostic is recorded separately and is not repeated by this script.
"""
from __future__ import annotations

from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys
import time

from guard_frontier import (HERE, acquire_frame, acquire_frontier, verify_frontier,
    source_prefix, acquire_domination, evaluate_terminal, verify_terminal, solve_frame,
    verify_frame_result, acquire_symbolic, satisfies)

sys.path.insert(0, str(HERE.parent / 'hall_push'))
sys.path.insert(0, str(HERE.parent / 'hall_push/boundary'))
from profile_frontier import acquire_frontier as acquire_old_frontier
from parameter_elimination import pure_eliminate, validate_pure_trace
from universal_solver import construct, reduce_constructed_target
from modulator import incidence_components
from compiler_frontier import solve_cnf, verify_result


def private_witness_family(m):
    blocks, edges = [], [(v, v + 1) for v in range(1, 3 * m)]
    for j in range(m):
        s, t, r = 3 * j + 1, 3 * j + 2, 3 * j + 3
        z, q, p, u, w = tuple(3 * m + 5 * j + offset for offset in range(1, 6))
        blocks.extend(((s, z), (t, q), (r, p), (u, w)))
        edges.append((s, u))
    return tuple(blocks) + tuple((-a, -b) for a, b in edges)


def equality_chain_source(m):
    # x_i^0,x_i^1 are numbered first; y_i^0,y_i^1 follow them.
    blocks = tuple((2 * i + 1, 2 * i + 2) for i in range(2 * m))
    edges = list(blocks)
    edges.extend((2 * i + 1, 2 * m + 2 * i + 2) for i in range(m))
    edges.extend((2 * i + 2, 2 * m + 2 * i + 1) for i in range(m))
    edges.extend((2 * i + 2, 2 * i + 4) for i in range(m - 1))
    return blocks + tuple((-a, -b) for a, b in edges)


def equality_chain_model(m, odd_bits):
    choices = [False] * m
    for index, take in zip(range(0, m, 2), odd_bits):
        choices[index] = take
    values = {}
    for i, take in enumerate(choices):
        values.update({2 * i + 1: not take, 2 * i + 2: take,
                       2 * m + 2 * i + 1: not take, 2 * m + 2 * i + 2: take})
    return values


def private_family_checks():
    rows = []
    for m in (1, 2, 4, 8, 16, 32, 64):
        started = time.monotonic()
        formula = private_witness_family(m)
        interface, _ = acquire_symbolic(formula)
        frame = acquire_frame(formula, interface.deleted, interface.resources)
        raw = acquire_frontier(frame)
        assert verify_frontier(raw)
        assert all(len(layer) == 1 for layer in raw.layers)
        assert all(rep.selected == 0 for layer in raw.layers for rep in layer.values())
        assert raw.operations['retained_states'] == 3 * m + 1
        assert raw.operations['transitions'] == 6 * m
        assert raw.operations['dominance_comparisons'] == 6 * m
        # The target is always the skip-all prefix.  Whenever taking a pin
        # loses coverage under this replacement, the certificate reserves an
        # actual private empty-guard witness resource for the lost block.
        reservations = sum(edge.kind == 'reservation' for mapping in raw.dominators
                           for proof in mapping.values() for edge in proof.matching)
        assert reservations == 3 * m
        old_width = None
        if m <= 4:
            old = acquire_old_frontier(formula, interface.deleted)
            old_width = len(old.layers[-1])
            assert old_width >= 1 << m
        processed = pure_eliminate(formula)
        assert validate_pure_trace(processed) and not processed.residual
        production = solve_frame(frame)
        assert production.certificate['kind'] == 'zero-pin-witness'
        assert verify_frame_result(frame, production)
        rows.append(dict(m=m, atoms=len(frame.atoms), source_symbols=sum(len(c) + 1 for c in formula),
            old_terminal_signature_lower_bound=1 << m, old_terminal_width_measured=old_width,
            raw_resource_frontier=raw.operations, actual_reservations=reservations,
            acquired_P3_triple_visits=interface.acquisition_triple_visits,
            pure_steps=len(processed.steps), production_probe=production.operations,
            seconds=round(time.monotonic() - started, 6)))
    return rows


def equality_chain_checks():
    rows = []
    for m in (1, 2, 3, 4, 6, 8):
        started = time.monotonic()
        original = equality_chain_source(m)
        target = construct(original)
        reduced = reduce_constructed_target(target)
        trace = pure_eliminate(reduced.formula)
        assert validate_pure_trace(trace) and not trace.steps and trace.residual == reduced.formula
        assert len(incidence_components(reduced.formula)) == 1
        interface, _ = acquire_symbolic(reduced.formula)
        frame = acquire_frame(reduced.formula, interface.deleted, interface.resources)
        assert len(frame.atoms) == 14 * m - 2 and len(frame.pins) == 12 * m
        assert frame.pins[:4 * m] == tuple(range(1, 4 * m + 1))
        assert len(interface.packing) == 4 * m
        cut = 4 * m
        remaining = ((1 << len(frame.pins)) - 1) ^ ((1 << cut) - 1)
        future_masks = tuple(frame.pin_neighbors[i] & remaining for i in range(cut))
        assert all(mask.bit_count() == 2 for mask in future_masks)
        assert sum(mask.bit_count() for mask in future_masks) == (
            sum(future_masks)).bit_count()
        assert not any(b < 2 * m for b, _, _, _ in frame.candidates)
        zero, zero_rep = source_prefix(frame, len(frame.pins), 0)
        probe = evaluate_terminal(frame, zero, zero_rep)
        assert probe.status == 'unsat' and verify_terminal(frame, zero, zero_rep, probe)
        prefixes = []
        for bits in product((False, True), repeat=(m + 1) // 2):
            model = equality_chain_model(m, bits)
            assert satisfies(original, model)
            occurrence_values = {i + 1: model[abs(literal)] == (literal > 0)
                                 for i, (_, literal) in enumerate(reduced.occurrences)}
            assert satisfies(reduced.formula, occurrence_values)
            selected = sum(1 << i for i, v in enumerate(frame.pins[:cut]) if occurrence_values[v])
            state, representative = source_prefix(frame, cut, selected)
            assert state.covered == (1 << (2 * m)) - 1
            assert state.future_blocked.bit_count() == 4 * m
            prefixes.append((state, representative))
        assert len({state.future_blocked for state, _ in prefixes}) == 1 << ((m + 1) // 2)
        for a, ar in prefixes:
            for b, br in prefixes:
                if ar != br:
                    assert acquire_domination(frame, a, ar, b, br) is None
        raw_operations = raw_width = None
        if m <= 2:
            raw = acquire_frontier(frame)
            assert verify_frontier(raw)
            raw_width = len(raw.layers[cut])
            assert raw_width >= len(prefixes)
            assert raw_width == 3 ** (2 * m)
            raw_operations = raw.operations
        compiled_operations = None
        compiled = solve_cnf(original)
        assert compiled.status == 'sat' and verify_result(original, compiled)
        assert compiled.certificate['kind'] == 'binary-source'
        assert compiled.operations['retained_states'] == 0
        compiled_operations = compiled.operations
        rows.append(dict(m=m, source=original if m <= 2 else None,
            source_atoms=4 * m, source_symbols=sum(len(c) + 1 for c in original),
            reduced_atoms=len(frame.atoms), pins=len(frame.pins), exterior_resources=len(frame.resources),
            pure_steps=len(trace.steps), full_incidence_components=1,
            center_cut=cut, actual_model_signatures=len(prefixes),
            proven_model_signature_lower_bound=1 << ((m + 1) // 2),
            all_false_pin_probe=probe.status, raw_cut_width=raw_width,
            raw_resource_frontier=raw_operations, actual_compiler=compiled_operations,
            acquired_P3_triple_visits=interface.acquisition_triple_visits,
            seconds=round(time.monotonic() - started, 6)))
    return rows


def main():
    started = time.monotonic()
    private = private_family_checks()
    adversarial = equality_chain_checks()
    receipt = dict(status='PASS', private_witness_family=private,
        no_pure_occurrence_family=adversarial,
        seconds=round(time.monotonic() - started, 3),
        source_sha256={name: sha256((HERE / name).read_bytes()).hexdigest()
                       for name in ('guard_frontier.py', 'source_binding.py', 'binary_source.py',
                                    'resource_experiments.py')},
        compiler_sha256=sha256((HERE.parent / 'hall_push/compiler_frontier.py').read_bytes()).hexdigest(),
        scope='Raw resource frontier measurements are separated from production probes and pure preprocessing. '
              'The equality-chain family is actual connected reduced occurrence CNF, survives the pure pass, '
              'and has an exponential same-suffix-signature obstruction. This script acquires no raw frontier for m>2; '
              'one earlier verified m=3 diagnostic is kept separately, with no larger expansion. '
              'The production source-binary receiver handles every listed member before occurrence translation. '
              'It is an easy 2-CNF family; this is a limitation of this specific frontier, not a SAT lower bound. '
              'Operation counters describe named events rather than every bit-machine step.')
    (HERE / 'evidence/resource_experiments.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
