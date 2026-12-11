"""Independent finite source/model checks and deliberately corrupted receipts."""
from __future__ import annotations

from copy import deepcopy
from dataclasses import replace
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sys
import time

from guard_frontier import (
    HERE, GuardState, PrefixWitness, Domination, MatchedResource, acquire_frame,
    acquire_frontier, acquire_domination, verify_domination, verify_frontier,
    source_prefix, transition_options, solve_frame, verify_frame_result,
    solve_by_resource_frontier, verify_resource_frontier_result, acquire_symbolic,
    satisfies, cell_map, verify_frame, ResourceResult, prune_candidates)


def partitions(values):
    values = tuple(values)
    if not values:
        yield ()
        return
    first, rest = values[0], values[1:]
    for partition in partitions(rest):
        yield ((first,),) + partition
        for i in range(len(partition)):
            yield partition[:i] + ((first,) + partition[i],) + partition[i + 1:]


def all_models(formula, atoms):
    return [dict(zip(atoms, bits)) for bits in product((False, True), repeat=len(atoms))
            if satisfies(formula, dict(zip(atoms, bits)))]


def completion_table(frame, models):
    successful = {sum(1 << i for i, v in enumerate(frame.pins) if model[v]) for model in models}
    return tuple(mask in successful for mask in range(1 << len(frame.pins)))


def raw_cell_available(frame, selected, block, resource):
    chosen = {v for i, v in enumerate(frame.pins) if selected & (1 << i)}
    for v in frame.blocks[block]:
        if v not in frame.resources[resource]:
            continue
        if all(tuple(sorted((v, p))) not in frame.edges for p in chosen):
            return True
    return False


def exhaustive_checks():
    counts = dict(sources=0, frames=0, actual_prefixes=0, availability_checks=0,
                  local_transition_checks=0, acquired_simulations=0, suffix_simulation_checks=0,
                  frontier_suffix_checks=0, source_decisions=0, sat=0, unsat=0)
    for n in range(5):
        atoms = tuple(range(1, n + 1))
        edges = tuple(combinations(atoms, 2))
        for blocks in partitions(atoms):
            for edge_mask in range(1 << len(edges)):
                formula = blocks + tuple((-a, -b) for j, (a, b) in enumerate(edges) if edge_mask & (1 << j))
                models = all_models(formula, atoms)
                counts['sources'] += 1
                interface, _ = acquire_symbolic(formula)
                result = solve_by_resource_frontier(interface)
                assert verify_resource_frontier_result(interface, result)
                assert (result.status == 'sat') == bool(models)
                counts['source_decisions'] += 1
                counts[result.status] += 1
                for pin_mask in range(1 << n):
                    pins = tuple(v for j, v in enumerate(atoms) if pin_mask & (1 << j))
                    try:
                        frame = acquire_frame(formula, pins)
                    except ValueError:
                        continue
                    counts['frames'] += 1
                    frontier = acquire_frontier(frame)
                    assert verify_frontier(frontier)
                    successful = completion_table(frame, models)
                    for index in range(len(pins) + 1):
                        actual = []
                        for selected in range(1 << index):
                            try:
                                state, rep = source_prefix(frame, index, selected)
                            except ValueError:
                                continue
                            counts['actual_prefixes'] += 1
                            actual.append((state, rep))
                            cells = cell_map(state)
                            for suffix in range(1 << (len(pins) - index)):
                                remaining_selected = suffix << index
                                for b in range(len(frame.blocks)):
                                    if state.covered & (1 << b):
                                        continue
                                    for q in range(len(frame.resources)):
                                        guarded = any(not guard & remaining_selected for guard in cells.get((b, q), ()))
                                        direct = raw_cell_available(frame, selected | remaining_selected, b, q)
                                        assert guarded == direct
                                        counts['availability_checks'] += 1
                            if index < len(pins):
                                for edge in transition_options(frame, index, state, rep):
                                    expected = source_prefix(frame, index + 1, edge.representative.selected)
                                    assert expected == (edge.target, edge.representative)
                                    counts['local_transition_checks'] += 1
                        for first, first_rep in actual:
                            for second, second_rep in actual:
                                proof = acquire_domination(frame, first, first_rep, second, second_rep)
                                if proof is None:
                                    continue
                                assert verify_domination(frame, index, first, first_rep, second, second_rep, proof)
                                counts['acquired_simulations'] += 1
                                for suffix in range(1 << (len(pins) - index)):
                                    selected = suffix << index
                                    assert (not successful[first_rep.selected | selected]
                                            or successful[second_rep.selected | selected])
                                    counts['suffix_simulation_checks'] += 1
                        for suffix in range(1 << (len(pins) - index)):
                            selected = suffix << index
                            before = any(successful[rep.selected | selected] for _, rep in actual)
                            after = any(successful[rep.selected | selected] for rep in frontier.layers[index].values())
                            assert before == after
                            counts['frontier_suffix_checks'] += 1
    return counts


def structural_examples():
    # p=1,q=2,v=3,w=4.  Equal resources retain existence while forgetting which
    # actual exterior witness remains, a strict coarsening of the old O mask.
    c4 = ((1, 2), (3, 4), (-1, -2), (-3, -4), (-1, -3), (-2, -4))
    frame = acquire_frame(c4, (1, 2))
    a, ar = source_prefix(frame, 2, 1)
    b, br = source_prefix(frame, 2, 2)
    assert a == b and ar.candidates != br.candidates
    outside_a = {v for p, v in ((1, 3), (2, 4)) if p == 1}
    outside_b = {v for p, v in ((1, 3), (2, 4)) if p == 2}
    assert outside_a != outside_b
    assert len(all_models(c4, frame.atoms)) == 2
    raw_result = solve_frame(frame, initial_probe=False)
    assert verify_frame_result(frame, raw_result)
    assert len(raw_result.certificate['automaton'].layers[-1]) == 1
    missing = next(v for v in (3, 4) if not raw_result.values[v])
    assert any(model[missing] for model in all_models(c4, frame.atoms))

    # A genuine nonidentity permutation of resources.
    swapped = ((1, 2), (3, 5), (4, 6), (-1, -2), (-3, -4), (-5, -6),
               (-1, -3), (-1, -6), (-2, -4), (-2, -5))
    frame2 = acquire_frame(swapped, (1, 2))
    a, ar = source_prefix(frame2, 2, 1)
    b, br = source_prefix(frame2, 2, 2)
    proof = acquire_domination(frame2, a, ar, b, br)
    assert proof is not None and verify_domination(frame2, 2, a, ar, b, br, proof)
    assert {(edge.left, edge.right) for edge in proof.matching} == {(0, 1), (1, 0)}

    # A covered row is safely forgotten only with its own empty-guard resource.
    reserved = ((1, 2), (3,))
    frame3 = acquire_frame(reserved, (1,))
    a, ar = source_prefix(frame3, 1, 1)
    b, br = source_prefix(frame3, 1, 0)
    reservation = acquire_domination(frame3, a, ar, b, br)
    assert reservation is not None and verify_domination(frame3, 1, a, ar, b, br, reservation)
    assert {edge.kind for edge in reservation.matching} == {'resource', 'reservation'}
    collision = acquire_frame(reserved + ((-2, -3),), (1,))
    x, xr = source_prefix(collision, 1, 1)
    y, yr = source_prefix(collision, 1, 0)
    assert acquire_domination(collision, x, xr, y, yr) is None
    # Actual-source primitive nontransitivity.  A group already mapped to B
    # cannot be moved to C merely because B->C: its member A lacks A->C.
    nontransitive = ((1, 2, 3), (-1, -6), (-5, -6), (-4, -3))
    chain_frame = acquire_frame(nontransitive, (1, 4, 5, 6))
    a, ar = source_prefix(chain_frame, 3, 4)
    b, br = source_prefix(chain_frame, 3, 1)
    c, cr = source_prefix(chain_frame, 3, 2)
    assert acquire_domination(chain_frame, a, ar, b, br) is not None
    assert acquire_domination(chain_frame, b, br, c, cr) is not None
    assert acquire_domination(chain_frame, a, ar, c, cr) is None
    kept, mapping = prune_candidates(chain_frame, {b: br, a: ar, c: cr}, {})
    assert set(kept) == {b, c} and mapping[a].target == b
    assert all(verify_domination(chain_frame, 3, state, {a: ar, b: br, c: cr}[state],
                                proof.target, kept[proof.target], proof) for state, proof in mapping.items())
    boundary_sources = (((1, 2), (-1, -3), (-3, -4)), ((-1, -2),), ((),), ((), (-1, -2)))
    for boundary in boundary_sources:
        interface, _ = acquire_symbolic(boundary)
        result = solve_by_resource_frontier(interface)
        assert verify_resource_frontier_result(interface, result)
        assert (result.status == 'sat') == bool(all_models(boundary, interface.atoms))
    return dict(c4_source=c4, c4_pins=frame.pins, raw_models=2, retained_terminal_states=1,
                old_outside_masks=[sorted(outside_a), sorted(outside_b)],
                exterior_goal_lost=missing, resource_swap_source=swapped,
                resource_swap=[[edge.left, edge.right] for edge in proof.matching],
                reservation_source=reserved, reservation_collision_rejected=True,
                nontransitive_source=nontransitive, nontransitive_pins=chain_frame.pins,
                nontransitive_cut=3, nontransitive_prefix_masks=[4, 1, 2],
                direct_group_removal_control=True, unowned_and_empty_source_controls=len(boundary_sources))


def mutation_checks():
    labels = []
    source = ((1, 2), (3, 5), (4, 6), (-1, -2), (-3, -4), (-5, -6),
              (-1, -3), (-1, -6), (-2, -4), (-2, -5))
    frame = acquire_frame(source, (1, 2))
    good = acquire_frontier(frame)
    assert verify_frontier(good)

    def reject(label, mutation):
        bad = deepcopy(good)
        mutation(bad)
        assert not verify_frontier(bad), label
        labels.append(label)

    reject('changed-source-hash', lambda x: setattr(x, 'frame', replace(x.frame, source_sha256='0' * 64)))
    reject('hidden-source-edge', lambda x: setattr(x, 'frame', replace(x.frame, formula=x.frame.formula + ((-3, -5),))))
    reject('missing-source-candidate', lambda x: setattr(x, 'frame', replace(x.frame, candidates=x.frame.candidates[1:])))
    reject('missing-layer', lambda x: setattr(x, 'layers', x.layers[:-1]))
    reject('missing-generated-transition', lambda x: setattr(x, 'transitions', (x.transitions[0][1:],) + x.transitions[1:]))
    reject('missing-candidate-domination', lambda x: x.dominators[0].pop(next(iter(x.dominators[0]))))
    reject('empty-retained-layer', lambda x: x.layers[-1].clear())
    reject('false-prefix-representative', lambda x: x.layers[-1].__setitem__(next(iter(x.layers[-1])), PrefixWitness(3, ())))
    reject('incomplete-live-guard-candidates', lambda x: x.layers[0].__setitem__(next(iter(x.layers[0])), PrefixWitness(0, ())))

    a, ar = source_prefix(frame, 2, 1)
    b, br = source_prefix(frame, 2, 2)
    proof = acquire_domination(frame, a, ar, b, br)
    bad = replace(proof, matching=proof.matching[:-1])
    assert not verify_domination(frame, 2, a, ar, b, br, bad)
    labels.append('missing-left-domain-resource')
    bad = replace(proof, matching=(proof.matching[0], replace(proof.matching[1], right=proof.matching[0].right)))
    assert not verify_domination(frame, 2, a, ar, b, br, bad)
    labels.append('noninjective-resource-map')
    edge = proof.matching[0]
    bad = replace(proof, matching=(replace(edge, guards=()),) + proof.matching[1:])
    assert not verify_domination(frame, 2, a, ar, b, br, bad)
    labels.append('omitted-common-row-guard-obligation')
    witness = edge.guards[0]
    bad = replace(proof, matching=(replace(edge, guards=(replace(witness, target_atom=999),) + edge.guards[1:]),) + proof.matching[1:])
    assert not verify_domination(frame, 2, a, ar, b, br, bad)
    labels.append('invented-source-guard-witness')

    reserved = acquire_frame(((1, 2), (3,)), (1,))
    a, ar = source_prefix(reserved, 1, 1)
    b, br = source_prefix(reserved, 1, 0)
    proof = acquire_domination(reserved, a, ar, b, br)
    matching = tuple(replace(edge, reservation_atom=3) if edge.kind == 'reservation' else edge for edge in proof.matching)
    assert not verify_domination(reserved, 1, a, ar, b, br, replace(proof, matching=matching))
    labels.append('wrong-reservation-atom')

    unsat_frame = acquire_frame(((1,), (2,), (-1, -2)), (1, 2))
    rejected = solve_frame(unsat_frame)
    assert rejected.status == 'unsat' and verify_frame_result(unsat_frame, rejected)
    bad = deepcopy(rejected)
    bad.certificate['outcomes'] = ()
    assert not verify_frame_result(unsat_frame, bad)
    labels.append('incomplete-terminal-rejection-cover')
    bad = deepcopy(rejected)
    bad.certificate['outcomes'][0][1].certificate['matching']['demand'] = []
    assert not verify_frame_result(unsat_frame, bad)
    labels.append('false-Hall-deficit')
    bad = deepcopy(rejected)
    bad.certificate['kind'] = 'unknown'
    assert not verify_frame_result(unsat_frame, bad)
    labels.append('unknown-frontier-certificate-mode')

    early = solve_frame(acquire_frame(((1, 2),), (1,)))
    assert early.certificate['kind'] == 'zero-pin-witness'
    early.status = 'unsat'
    assert not verify_frame_result(early.certificate['frame'], early)
    labels.append('positive-probe-used-as-negative-certificate')
    return labels


def universal_checks():
    sys.path.insert(0, str(HERE.parent / 'hall_push'))
    from compiler_frontier import solve_cnf, verify_result, solve_reduced, verify_reduced, CompiledResult
    from parameter_elimination import pure_eliminate
    literals = (1, -1, 2, -2)
    clauses = [()] + [(literal,) for literal in literals] + list(combinations(literals, 2))
    formulas = [()]
    for length in range(1, 4):
        formulas.extend(combinations(clauses, length))
    binary_count = len(formulas)
    triples = tuple(tuple(v if positive else -v for v, positive in zip((1, 2, 3), bits))
                    for bits in product((False, True), repeat=3))
    for length in range(1, 5):
        formulas.extend(combinations(triples, length))
    formulas.append(((1, 2, 3), (-1,), (-2,), (-3,)))
    counts = dict(sources=0, sat=0, unsat=0, profile_agreements=0, backend_mutations_rejected=0,
                  binary_source_dispatches=0, occurrence_dispatches=0)
    for formula in formulas:
        result = solve_cnf(formula)
        assert verify_result(formula, result)
        expected = bool(all_models(formula, (1, 2, 3)))
        assert (result.status == 'sat') == expected
        assert result.certificate['backend_kind'] == 'resource'
        if result.certificate['kind'] == 'binary-source':
            counts['binary_source_dispatches'] += 1
        else:
            assert result.certificate['kind'] == 'occurrence-frontier'
            assert result.certificate['backend'].certificate['backend_kind'] == 'resource'
            counts['occurrence_dispatches'] += 1
        baseline = solve_cnf(formula, backend='profile')
        assert verify_result(formula, baseline) and baseline.status == result.status
        counts['sources'] += 1
        counts[result.status] += 1
        counts['profile_agreements'] += 1
    assert counts['binary_source_dispatches'] == binary_count
    formula = ((1, 2, 3), (-1,), (-2,), (-3,))
    result = solve_cnf(formula)
    for label in ('unknown', 'profile'):
        bad = deepcopy(result)
        bad.certificate['backend'].certificate['backend_kind'] = label
        assert not verify_result(formula, bad)
        counts['backend_mutations_rejected'] += 1
    # Source-scoped pure elimination cannot accept a hidden strengthening.
    original = ((1, 2),)
    hidden = pure_eliminate(original, continuation=((),))
    forged = CompiledResult('unsat', certificate={'kind': 'empty-clause', 'pure_trace': hidden,
                                                'backend_kind': 'resource'})
    assert not verify_reduced(original, forged)
    counts['backend_mutations_rejected'] += 1
    for source in (((1,), (-1,)), ((),), (), ((1, 1, -1),), ((1, 2), (-1, -2))):
        result = solve_cnf(source)
        assert verify_result(source, result)
    return counts


def main():
    started = time.monotonic()
    checks = exhaustive_checks()
    examples = structural_examples()
    mutations = mutation_checks()
    universal = universal_checks()
    receipt = dict(status='PASS', exhaustive=checks, structural_examples=examples,
        rejected_mutations=mutations, universal_CNF=universal,
        seconds=round(time.monotonic() - started, 3),
        source_sha256={name: sha256((HERE / name).read_bytes()).hexdigest()
                       for name in ('guard_frontier.py', 'source_binding.py', 'test_resource_frontier.py')},
        compiler_sha256=sha256((HERE.parent / 'hall_push/compiler_frontier.py').read_bytes()).hexdigest(),
        scope='Exhaustive graph/positive-block partitions on 0..4 atoms and every valid deletion frame; '
              'direct Boolean-model suffix references, guard availability, local recurrence, acquired injections, '
              'source-bound complete negative receipts, and arbitrary-CNF constructor/reduction/pure/lift composition. '
              'Finite tests supplement the general proofs; they do not establish universal polynomial cost.')
    path = HERE / 'evidence/resource_frontier_checks.json'
    path.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
