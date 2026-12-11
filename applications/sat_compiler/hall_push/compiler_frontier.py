"""Complete CNF composition through occurrence translation and profile pruning.

Construction, acquisition, retained frontier work, matching, and verification
are explicit. Completeness does not assert a polynomial frontier-size bound.
"""
from dataclasses import dataclass, field
from pathlib import Path
import sys
from typing import Any

from profile_frontier import (acquire_symbolic, solve_by_frontier, verify_frontier_result)
from universal_solver import (construct, reduce_constructed_target, lift_reduced,
                              reconstruct, satisfies)
from modulator import incidence_components
sys.path.insert(0, str(Path(__file__).resolve().parent / 'boundary'))
from parameter_elimination import pure_eliminate, validate_pure_trace


@dataclass
class CompiledResult:
    status: str
    values: dict[int, bool] = field(default_factory=dict)
    certificate: dict[str, Any] = field(default_factory=dict)
    operations: dict[str, int] = field(default_factory=dict)


def solve_reduced(formula):
    trace = pure_eliminate(formula)
    components = incidence_components(trace.residual)
    if components is None:
        return CompiledResult('unsat', certificate={'kind': 'empty-clause', 'pure_trace': trace})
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
        backend = solve_by_frontier(interface)
        outcomes.append((i, backend))
        ops['acquisition_triple_visits'] += interface.acquisition_triple_visits
        for key in ('retained_states', 'transitions', 'candidate_states',
                    'dominance_comparisons', 'pins', 'matching_calls'):
            ops[key] += backend.operations[key]
        ops['maximum_width'] = max(ops['maximum_width'], backend.operations['maximum_width'])
        if backend.status == 'unsat':
            return CompiledResult('unsat', certificate={'kind': 'components', 'pure_trace': trace,
                                  'outcomes': tuple(outcomes)}, operations=ops)
        if set(values).intersection(backend.values):
            raise AssertionError('Full source-incidence components must have disjoint atoms.')
        values.update(backend.values)
    return CompiledResult('sat', trace.lift(values),
                          {'kind': 'components', 'pure_trace': trace, 'outcomes': tuple(outcomes)}, ops)


def verify_reduced(formula, result):
    try:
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
            if interface is None or not verify_frontier_result(interface, backend):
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


def solve_cnf(formula):
    target = construct(formula)
    reduced = reduce_constructed_target(target)
    backend = solve_reduced(reduced.formula)
    operations = dict(backend.operations, source_symbols=sum(len(c)+1 for c in target.source),
                      translated_symbols=sum(len(c)+1 for c in target.cnf),
                      reduced_symbols=sum(len(c)+1 for c in reduced.formula))
    if backend.status == 'unsat':
        return CompiledResult('unsat', {}, {'source': target.source, 'backend': backend}, operations)
    lifted = lift_reduced(reduced, backend.values)
    values = reconstruct(target, lifted)
    if not satisfies(target.source, values):
        raise AssertionError('Reconstructed assignment did not satisfy the original source.')
    return CompiledResult('sat', values, {'source': target.source, 'backend': backend}, operations)


def verify_result(formula, result):
    try:
        target = construct(formula)
        if result.certificate['source'] != target.source:
            return False
        reduced = reduce_constructed_target(target)
        backend = result.certificate['backend']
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
