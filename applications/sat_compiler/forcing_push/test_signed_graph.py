"""Exact small-instance controls for the concrete signed graph compiler.

Independent truth-table counts are compared with actual graph matching sums.
These finite checks supplement the mathematical proof and are not a universal
runtime bound or a formal proof of Python execution.
"""
from fractions import Fraction
from itertools import product
from dataclasses import replace
import json
import time

from signed_graph import (Literal, GraphBuilder, WeightedGraph, compile_cnf,
                          compile_formula, evaluate, brute_model_count,
                          exact_reference_partition, check_interface)


def induced(graph, retained):
    dense = {old: new for new, old in enumerate(retained)}
    return WeightedGraph(len(retained), tuple((dense[a], dense[b], w)
        for a, b, w in graph.edges if a in dense and b in dense))


def actual_support(graph):
    support = WeightedGraph(graph.vertex_count,
                            tuple((a, b, Fraction(1)) for a, b, _ in graph.edges))
    value, _ = exact_reference_partition(support)
    return value > 0


def main():
    started = time.monotonic()
    graph = GraphBuilder()
    graph.eq4()
    eq = graph.freeze()
    for bits in product((False, True), repeat=4):
        retained = [i for i in range(4) if not bits[i]] + [4, 5]
        value, _ = exact_reference_partition(induced(eq, retained))
        assert value == int(len(set(bits)) == 1)
    cancellation = induced(eq, [2, 3, 4, 5])
    assert exact_reference_partition(cancellation)[0] == 0
    assert actual_support(cancellation)
    for width in (1, 2, 3):
        builder = GraphBuilder()
        builder.clause(width)
        for bits in product((False, True), repeat=width):
            retained = [j for i in range(width) if not bits[i] for j in (2*i, 2*i+1)]
            value, _ = exact_reference_partition(induced(builder.freeze(), retained))
            assert value == int(any(bits))
    p = lambda i: Literal(i)
    n = lambda i: Literal(i, True)
    examples = [
        ('empty_domain_true', 0, ()),
        ('unused_variables', 3, ()),
        ('empty_clause', 0, ((),)),
        ('positive_unit', 1, ((p(0),),)),
        ('negative_unit', 1, ((n(0),),)),
        ('contradictory_units', 1, ((p(0),), (n(0),))),
        ('repeated_literal_tautology', 1, ((p(0), p(0), n(0)),)),
        ('binary_clause', 2, ((p(0), p(1)),)),
        ('ternary_clause', 3, ((p(0), n(1), p(2)),)),
        ('repeated_binary_clause_cycle', 2, ((p(0), p(1)), (p(0), p(1)))),
        ('signed_triangle', 3, ((p(0), p(1)), (n(1), p(2)), (n(2), n(0)))),
    ]
    rows = []
    alphabet = {Fraction(-2), Fraction(-1), Fraction(-1, 12), Fraction(1, 6),
                Fraction(1), Fraction(2)}
    for label, arity, formula in examples:
        compiled = compile_cnf(arity, formula)
        expected = brute_model_count(arity, formula)
        value, states = exact_reference_partition(compiled.graph)
        assert value == expected, (label, value, expected)
        assert {w for _, _, w in compiled.graph.edges} <= alphabet
        rows.append({'case': label, 'variables': arity, 'source_literals': compiled.source_literals,
                     'vertices': compiled.graph.vertex_count, 'edges': len(compiled.graph.edges),
                     'exact_partition': str(value), 'model_count': expected, 'visited_states': states})
    # A long clause tests the parsimonious normalization per original assignment.
    wide = ((p(0), n(1), p(2), p(3)), (p(1), n(3)))
    compiled = compile_cnf(4, wide)
    auxiliary_count = compiled.lowered_variables - 4
    for original in product((False, True), repeat=4):
        extensions = sum(evaluate(compiled.lowered_clauses, original + extra)
                         for extra in product((False, True), repeat=auxiliary_count))
        assert extensions == int(evaluate(wide, original))
    assert compiled.lowered_literals <= 7 * compiled.source_literals
    sparse, names = compile_formula(((Literal(10**30), Literal(7, True)),))
    assert names == (7, 10**30)
    assert sparse.original_variables == 2
    assert exact_reference_partition(sparse.graph)[0] == 3
    # The graph composition theorem must not be applied after violating its
    # actual block/wire/weight hypotheses.
    check = compile_cnf(1, ((p(0),),))
    altered_graph = WeightedGraph(check.graph.vertex_count,
                                  check.graph.edges[1:])
    breakers = [replace(check, wires=check.wires + (check.wires[0],)),
                replace(check, boundary_ports=check.boundary_ports[:-1]),
                replace(check, blocks=check.blocks[:-1]),
                replace(check, graph=altered_graph)]
    for broken in breakers:
        try:
            check_interface(broken)
        except ValueError:
            pass
        else:
            raise AssertionError('An invalid assembly interface was accepted.')
    for arity, formula in [(-1, ()), (1, ((Literal(1),),)), (1, ((Literal(0, 1),),))]:
        try:
            compile_cnf(arity, formula)
        except ValueError:
            pass
        else:
            raise AssertionError('Invalid source accepted.')
    receipt = {
        'status': 'PASS', 'primitive_EQ4_cases': 16, 'primitive_OR_cases': 14,
        'actual_cancellation_matching_control': True, 'global_cases': rows,
        'wide_clause_assignment_cases': 16,
        'wide_clause_vertices': compiled.graph.vertex_count,
        'sparse_name_renaming': True, 'invalid_source_controls': 3,
        'invalid_interface_controls': 4,
        'seconds': round(time.monotonic()-started, 3),
        'scope': 'Exact finite primitive tables, independent source/model vs graph/partition '
                 'checks, and parsimonious wide-clause checks. No polynomial evaluator claim.'}
    print(json.dumps(receipt, indent=2), flush=True)


if __name__ == '__main__':
    main()
