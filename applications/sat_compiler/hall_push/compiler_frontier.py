"""Complete CNF composition through source-acquired resource simulation.

Construction, acquisition, retained frontier work, matching, and verification
are explicit. Completeness does not assert a polynomial frontier-size bound.
"""
from dataclasses import dataclass, field
from pathlib import Path
import sys
from typing import Any

from profile_frontier import (acquire_symbolic, solve_by_frontier, verify_frontier_result)
from universal_solver import (construct, reduce_constructed_target, lift_reduced,
                              reconstruct, satisfies, source)
from modulator import incidence_components
sys.path.insert(0, str(Path(__file__).resolve().parent / 'boundary'))
from parameter_elimination import pure_eliminate, validate_pure_trace
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'resource_push'))
from guard_frontier import solve_by_resource_frontier, verify_resource_frontier_result
from binary_source import solve_binary, verify_binary


@dataclass
class CompiledResult:
    status: str
    values: dict[int, bool] = field(default_factory=dict)
    certificate: dict[str, Any] = field(default_factory=dict)
    operations: dict[str, int] = field(default_factory=dict)


def backend_functions(kind):
    if kind == 'resource':
        return solve_by_resource_frontier, verify_resource_frontier_result
    if kind == 'profile':
        return solve_by_frontier, verify_frontier_result
    raise ValueError('Unknown source frontier backend.')


def solve_reduced(formula, backend='resource'):
    solve_backend, _ = backend_functions(backend)
    trace = pure_eliminate(formula)
    components = incidence_components(trace.residual)
    if components is None:
        return CompiledResult('unsat', certificate={'kind': 'empty-clause', 'pure_trace': trace,
                                                   'backend_kind': backend})
    outcomes = []
    values = {}
    ops = {'component_count': len(components), 'retained_states': 0, 'transitions': 0,
           'candidate_states': 0, 'dominance_comparisons': 0, 'maximum_width': 0,
           'pins': 0, 'matching_calls': 0, 'acquisition_triple_visits': 0,
           'pure_steps': len(trace.steps),
           'pure_literal_reads': trace.costs.get('polarity_literal_reads', 0) +
                                 trace.costs.get('substitution_literal_reads', 0)}
    for i, component in enumerate(components):
        interface, reason = acquire_symbolic(component)
        if interface is None:
            raise ValueError('Component did not meet the source grammar: ' + reason)
        outcome = solve_backend(interface)
        outcomes.append((i, outcome))
        ops['acquisition_triple_visits'] += interface.acquisition_triple_visits
        for key, count in outcome.operations.items():
            if key.startswith('maximum_'):
                ops[key] = max(ops.get(key, 0), count)
            else:
                ops[key] = ops.get(key, 0) + count
        if outcome.status == 'unsat':
            return CompiledResult('unsat', certificate={'kind': 'components', 'pure_trace': trace,
                                  'outcomes': tuple(outcomes), 'backend_kind': backend}, operations=ops)
        if set(values).intersection(outcome.values):
            raise AssertionError('Full source-incidence components must have disjoint atoms.')
        values.update(outcome.values)
    return CompiledResult('sat', trace.lift(values),
                          {'kind': 'components', 'pure_trace': trace, 'outcomes': tuple(outcomes),
                           'backend_kind': backend}, ops)


def verify_reduced(formula, result):
    try:
        if (not isinstance(result, CompiledResult) or result.status not in ('sat', 'unsat')
                or not isinstance(result.values, dict)
                or any(type(value) is not bool for value in result.values.values())
                or (result.status == 'unsat' and result.values)):
            return False
        _, verify_backend = backend_functions(result.certificate['backend_kind'])
        trace = result.certificate['pure_trace']
        source = tuple(tuple(clause) for clause in formula)
        if (trace.source != source or trace.effective_source != source
                or not validate_pure_trace(trace)):
            return False
        components = incidence_components(trace.residual)
        if components is None:
            return result.status == 'unsat' and result.certificate.get('kind') == 'empty-clause'
        if result.certificate.get('kind') != 'components':
            return False
        seen, values = set(), {}
        for i, backend in result.certificate['outcomes']:
            if type(i) is not int or i in seen or not 0 <= i < len(components):
                return False
            seen.add(i)
            interface, _ = acquire_symbolic(components[i])
            if interface is None or not verify_backend(interface, backend):
                return False
            if backend.status == 'unsat':
                return result.status == 'unsat'
            if set(values).intersection(backend.values):
                return False
            values.update(backend.values)
        return (result.status == 'sat' and seen == set(range(len(components)))
                and result.values == trace.lift(values) and satisfies(formula, result.values))
    except (AttributeError, KeyError, TypeError, ValueError, IndexError):
        return False


def solve_cnf(formula, backend='resource'):
    backend_functions(backend)
    f = source(formula)
    if backend == 'resource' and all(len(clause) <= 2 for clause in f):
        binary = solve_binary(f)
        operations = dict(component_count=0, retained_states=0, transitions=0, candidate_states=0,
            dominance_comparisons=0, maximum_width=0, pins=0, matching_calls=0,
            acquisition_triple_visits=0, pure_steps=0, pure_literal_reads=0,
            source_binary_calls=1, source_symbols=sum(len(c) + 1 for c in f),
            translated_symbols=0, reduced_symbols=0)
        operations.update({'binary_' + key: count for key, count in binary.operations.items()})
        return CompiledResult(binary.status, binary.values,
            {'kind': 'binary-source', 'source': f, 'binary': binary, 'backend_kind': backend}, operations)
    target = construct(f)
    reduced = reduce_constructed_target(target)
    outcome = solve_reduced(reduced.formula, backend=backend)
    operations = dict(outcome.operations, source_symbols=sum(len(c)+1 for c in target.source),
                      translated_symbols=sum(len(c)+1 for c in target.cnf),
                      reduced_symbols=sum(len(c)+1 for c in reduced.formula))
    if outcome.status == 'unsat':
        return CompiledResult('unsat', {}, {'kind': 'occurrence-frontier', 'source': target.source, 'backend': outcome,
                                          'backend_kind': backend}, operations)
    lifted = lift_reduced(reduced, outcome.values)
    values = reconstruct(target, lifted)
    if not satisfies(target.source, values):
        raise AssertionError('Reconstructed assignment did not satisfy the original source.')
    return CompiledResult('sat', values, {'kind': 'occurrence-frontier', 'source': target.source, 'backend': outcome,
                                        'backend_kind': backend}, operations)


def verify_result(formula, result):
    try:
        if (not isinstance(result, CompiledResult) or result.status not in ('sat', 'unsat')
                or not isinstance(result.values, dict)
                or any(type(value) is not bool for value in result.values.values())
                or (result.status == 'unsat' and result.values)):
            return False
        f = source(formula)
        if result.certificate['source'] != f:
            return False
        if result.certificate.get('kind') == 'binary-source':
            binary = result.certificate['binary']
            return (result.certificate['backend_kind'] == 'resource'
                    and verify_binary(f, binary) and result.status == binary.status
                    and result.values == binary.values)
        if result.certificate.get('kind') != 'occurrence-frontier':
            return False
        target = construct(f)
        if result.certificate['source'] != target.source:
            return False
        reduced = reduce_constructed_target(target)
        backend = result.certificate['backend']
        if result.certificate['backend_kind'] != backend.certificate.get('backend_kind'):
            return False
        if not verify_reduced(reduced.formula, backend):
            return False
        if result.status == 'unsat':
            return backend.status == 'unsat'
        if result.status != 'sat' or backend.status != 'sat':
            return False
        if not isinstance(result.values, dict) or any(type(x) is not bool for x in result.values.values()):
            return False
        lifted = lift_reduced(reduced, backend.values)
        return result.values == reconstruct(target, lifted) and satisfies(target.source, result.values)
    except (AttributeError, KeyError, TypeError, ValueError, IndexError):
        return False
