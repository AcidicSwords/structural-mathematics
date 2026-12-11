"""Independent fixed-parameter semantic checks and shared-storage measurements."""
from collections import Counter
from dataclasses import asdict, replace
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import time

from symbolic_matching import acquire_symbolic, evaluate, verify_evaluation, verify_interface
from test_theory import partitions


def actual_models(formula, atoms):
    # Direct truth-table semantics, independent of the residual and matching code.
    return [dict(zip(atoms, bits)) for bits in product((False, True), repeat=len(atoms))
            if all(any(bits[atoms.index(abs(v))] == (v > 0) for v in clause)
                   for clause in formula)]


def check_fixed_assignments(formula, counts):
    interface, reason = acquire_symbolic(formula)
    assert interface is not None, reason
    assert verify_interface(interface)
    models = actual_models(interface.formula, interface.atoms)
    accepted_parameters = {tuple(model[v] for v in interface.deleted) for model in models}
    counts['source_instances'] += 1
    counts['source_sat'] += bool(models)
    counts['source_unsat'] += not bool(models)
    storage = interface.storage()
    counts['total_predicate_nodes'] += storage['predicate_nodes']
    counts['total_predicate_references'] += storage['predicate_references']
    counts['total_blocker_references'] += storage['blocker_references']
    counts['total_unique_exclusion_edges'] += storage['unique_exclusion_edges']
    counts['largest_predicate_nodes'] = max(counts['largest_predicate_nodes'], storage['predicate_nodes'])
    counts['largest_predicate_references'] = max(counts['largest_predicate_references'], storage['predicate_references'])
    assert storage['materialized_parameter_assignments'] == 0
    for bits in product((False, True), repeat=len(interface.deleted)):
        alpha = dict(zip(interface.deleted, bits))
        outcome = evaluate(interface, alpha)
        expected = bits in accepted_parameters
        assert (outcome.status == 'sat') == expected, (formula, alpha, outcome)
        assert verify_evaluation(interface, outcome)
        assert outcome.operations['parameter_assignments_evaluated'] == 1
        if expected:
            assert outcome.values in models
            assert tuple(outcome.values[v] for v in interface.deleted) == bits
        counts['fixed_parameter_assignments'] += 1
        counts['fixed_parameter_' + outcome.status] += 1
    return interface


def main():
    started = time.monotonic()
    corpus = Counter()
    for n in range(5):
        pairs = tuple(combinations(range(1, n+1), 2))
        for blocks in partitions(n):
            for mask in range(1 << len(pairs)):
                formula = blocks + tuple((-a, -b) for j, (a, b) in enumerate(pairs)
                                         if mask & (1 << j))
                check_fixed_assignments(formula, corpus)
    assert corpus['source_instances'] == 1006
    assert corpus['source_sat'] == 585 and corpus['source_unsat'] == 421

    extras = Counter()
    for formula in ((), ((),), ((1, 1, 2), (-1, -2)),
                    ((-1, -2),), ((-1, -2), (-2, -3)),
                    ((4,), (-1, -2), (-2, -3), (-3, -4)),
                    ((1, 3), (-1, -2), (-3, -4)),
                    ((1, 2), (), (-1, -3)),
                    ((1, 2), (-1, -2), (-2, -1)),
                    ((100, 1000), (-100, -7), (-7, -300), (-300, -1000))):
        check_fixed_assignments(formula, extras)

    # The structural reader rejects altered source predicates.
    interface, _ = acquire_symbolic(((4,), (-1, -2), (-2, -3), (-3, -4)))
    assert interface.blocker_inputs == ((4, (3,)),)
    assert not verify_interface(replace(interface, blocker_inputs=((4, ()),)))
    assert not verify_interface(replace(interface, safety_inputs=()))
    # Matching readout rejects an omitted Hall demand.
    empty, _ = acquire_symbolic(((),))
    negative = empty.evaluate({})
    negative.certificate['backend']['demand'] = []
    assert not verify_evaluation(empty, negative)
    # A source model with the wrong pinned value is not a valid fixed-alpha answer.
    pin, _ = acquire_symbolic(((-1, -2), (-2, -3)))
    positive = pin.evaluate({1: True, 2: False, 3: False})
    assert positive.status == 'sat'
    positive.values[1] = False
    assert not verify_evaluation(pin, positive)
    # Unsupported grammar and malformed parameters cannot become UNSAT proofs.
    for formula in (((1,), (1, 2)), ((1, -2),), ((-1,),), ((-1, -1),)):
        assert acquire_symbolic(formula)[0] is None
    malformed = 0
    for alpha in ({}, {1: 1, 2: False, 3: False}, {1: True, 2: False, 3: False, 4: False}):
        try:
            pin.evaluate(alpha)
        except ValueError:
            malformed += 1
    assert malformed == 3

    # A connected translated family has exponentially many parameters but a
    # linear shared predicate DAG. Only one specified alpha is evaluated.
    from reduced_core_parameter_test import family
    from universal_solver import construct, reduce_constructed_target, lift_reduced, reconstruct
    large_rows = []
    for m in (1, 2, 4, 8, 16):
        formula, source_model = family(m)
        reduced = reduce_constructed_target(construct(formula))
        interface, _ = acquire_symbolic(reduced.formula)
        source_occurrence_model = {
            i+1: source_model.get(abs(literal), False) == (literal > 0)
            for i, (_, literal) in enumerate(reduced.occurrences)}
        alpha = {v: source_occurrence_model[v] for v in interface.deleted}
        outcome = interface.evaluate(alpha)
        assert outcome.status == 'sat' and verify_evaluation(interface, outcome)
        decoded = reconstruct(reduced.target, lift_reduced(reduced, outcome.values))
        assert all(any(decoded.get(abs(v), False) == (v > 0) for v in clause) for clause in formula)
        storage = interface.storage()
        assert storage['parameters'] == 3*(m+1)
        assert storage['predicate_nodes'] == 19*m+10
        assert storage['predicate_references'] == 19*m+9
        large_rows.append({'m': m, **storage,
                           'parameter_space_size': 1 << storage['parameters'],
                           'parameter_assignments_evaluated': 1,
                           'acquisition_triple_visits': interface.acquisition_triple_visits})

    here = Path(__file__).parent
    receipt = {
        'status': 'PASS', 'exhaustive_graph_partition_corpus': dict(corpus),
        'extra_semantic_corpus': dict(extras),
        'negative_controls': {'mutated_predicates_rejected': 2,
                              'omitted_hall_demand_rejected': 1,
                              'wrong_parameter_witness_rejected': 1,
                              'unsupported_grammars_distinguished': 4,
                              'malformed_parameters_rejected': malformed},
        'connected_reduced_source_storage': large_rows,
        'seconds': round(time.monotonic()-started, 3),
        'implementation_sha256': hashlib.sha256((here/'symbolic_matching.py').read_bytes()).hexdigest(),
        'test_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope': 'All fixed acquired-parameter assignments checked against original-model existence. '
                 'Acquisition materializes no parameter assignments; each evaluation receives one. '
                 'Shared representation and pointwise readout are polynomial; existential parameter '
                 'search and raw-model counting are not asserted to have polynomial cost.'}
    (here/'symbolic_matching_checks.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
