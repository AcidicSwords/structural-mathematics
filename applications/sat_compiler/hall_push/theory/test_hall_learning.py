"""Exact semantic references, invalid-certificate controls, and cost receipts."""
from collections import Counter, defaultdict
from copy import deepcopy
from dataclasses import asdict, replace
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import time

from hall_learning import (HallCube, acquire_symbolic, learn_from_hall, parameter_dpll,
                           read_parameter_refutation, solve_lazy, verify_cube, verify_lazy)
from pin_profiles import acquire_profile, dominates, equivalent, transfer_model, verify_profile
from test_theory import partitions
from modulator import incidence_components


def models(formula, atoms):
    out = []
    for bits in product((False, True), repeat=len(atoms)):
        values = dict(zip(atoms, bits))
        if all(any(values[abs(v)] == (v > 0) for v in clause) for clause in formula):
            out.append(values)
    return out


def hall_unit_family(m):
    """One connected, all-owned source; a Hall cut forces pin1 without a unit source clause."""
    assert m >= 1
    k = 3*m
    a, b, c = k+1, k+2, k+3
    blocks = [(1, a), (b, c)]
    for j in range(m):
        pins = tuple(v for v in range(3*j+1, 3*j+4) if v != 1)
        blocks.append(pins+(k+4+j,))
    edges = [(v, v+1) for v in range(1, k)] + [(a,b), (a,c), (b,c)]
    return tuple(blocks)+tuple((-u,-v) for u,v in edges)


def many_profile_family(m):
    """Exactly 2**m safe terminal profiles in one connected acquired source."""
    blocks = tuple(tuple(range(3*j+1,3*j+4))+(3*m+j+1,) for j in range(m))
    return blocks+tuple((-v,-v-1) for v in range(1,3*m))


def main():
    started = time.monotonic()
    corpus, profiles = Counter(), Counter()
    for n in range(5):
        pairs = tuple(combinations(range(1,n+1),2))
        for blocks in partitions(n):
            for mask in range(1 << len(pairs)):
                formula = blocks+tuple((-a,-b) for j,(a,b) in enumerate(pairs) if mask&(1<<j))
                interface, _ = acquire_symbolic(formula)
                actual = models(formula, interface.atoms)
                outcome = solve_lazy(formula)
                assert outcome.status in ('sat','unsat')
                assert (outcome.status == 'sat') == bool(actual)
                assert verify_lazy(formula, outcome)
                corpus['sources'] += 1
                corpus[outcome.status] += 1
                for key in ('matching_queries','learned_hall_cuts','parameter_search_nodes',
                            'parameter_literal_reads','parameter_unit_steps','parameter_splits'):
                    corpus[key] += outcome.operations[key]
                for data in outcome.certificate['hall_cubes']:
                    cube = HallCube(tuple(data['demands']),tuple(data['resources']),tuple(data['blockers']),
                                    tuple(data['clause']),tuple(map(tuple,data['private_witnesses'])))
                    assert verify_cube(interface,cube)
                    assert all(any(model[abs(v)] == (v>0) for v in cube.clause) for model in actual)
                    corpus['source_model_cut_checks'] += len(actual)
                # Test every exact-profile equivalence and dominance relation,
                # including the model maps rather than only SAT statuses.
                states, fibers = [], defaultdict(list)
                for bits in product((False,True),repeat=len(interface.deleted)):
                    selected = tuple(v for v,value in zip(interface.deleted,bits) if value)
                    p = acquire_profile(interface,selected)
                    assert verify_profile(interface,p)
                    states.append(p)
                    fibers[selected] = [w for w in actual if all(w[v] == (v in selected) for v in interface.deleted)]
                    profiles['specified_profiles'] += 1
                for first in states:
                    for second in states:
                        if not dominates(first,second):
                            continue
                        profiles['dominance_relations'] += 1
                        assert len(fibers[first.selected]) <= len(fibers[second.selected])
                        for model in fibers[first.selected]:
                            lifted = transfer_model(interface,first.selected,second.selected,model)
                            assert lifted in fibers[second.selected]
                            profiles['model_transfers'] += 1
                            if equivalent(first,second):
                                assert transfer_model(interface,second.selected,first.selected,lifted) == model
                        if equivalent(first,second):
                            assert len(fibers[first.selected]) == len(fibers[second.selected])
                            profiles['equal_profile_fiber_checks'] += 1
    assert corpus['sources'] == 1006 and corpus['sat'] == 585 and corpus['unsat'] == 421

    # Per-cut generalization is checked for every fixed pin assignment, including
    # cases not visited by lazy search, over two adversarial actual source graphs.
    cut_cases = [((4,5),(1,2,3,6),(-1,-2),(-2,-3),(-1,-4),(-3,-5),(-4,-5)),
                 ((4,),(1,2,3,5),(-1,-2),(-2,-3),(-3,-4))]
    generalized = 0
    for formula in cut_cases:
        interface,_ = acquire_symbolic(formula)
        actual = models(formula,interface.atoms)
        for bits in product((False,True),repeat=len(interface.deleted)):
            alpha = dict(zip(interface.deleted,bits))
            outcome = interface.evaluate(alpha)
            if outcome.status != 'unsat' or outcome.certificate['kind'] != 'conditional-matching':
                continue
            cube,_ = learn_from_hall(interface,outcome)
            assert verify_cube(interface,cube)
            assert all(any(w[abs(lit)] == (lit>0) for lit in cube.clause) for w in actual)
            for other in product((False,True),repeat=len(interface.deleted)):
                beta = dict(zip(interface.deleted,other))
                if not any(beta[abs(lit)] == (lit>0) for lit in cube.clause):
                    assert not any(all(w[s] == beta[s] for s in interface.deleted) for w in actual)
                    generalized += 1

    # A representative-only cut is unsound: both actual candidates must be blocked.
    f = cut_cases[0]
    interface,_ = acquire_symbolic(f)
    failed = interface.evaluate({1:True,2:False,3:True})
    cube,_ = learn_from_hall(interface,failed)
    assert cube.clause == (-1,-3)
    wrong = replace(cube,blockers=(1,),clause=(-1,),private_witnesses=((1,4),))
    assert not verify_cube(interface,wrong)
    assert interface.evaluate({1:True,2:False,3:False}).status == 'sat'
    malformed = [replace(cube,demands=([0],)),replace(cube,blockers=([1],)),
                 replace(cube,blockers=(True,3)),replace(cube,clause=(-1.0,-3)),
                 replace(cube,private_witnesses=((1,4),(3,4)))]
    assert all(not verify_cube(interface,proposal) for proposal in malformed)

    # Omitting a positive demand pin wrongly turns a learned unit into global rejection.
    unit_source = hall_unit_family(1)
    interface,_ = acquire_symbolic(unit_source)
    unit,_ = learn_from_hall(interface,interface.evaluate({s:False for s in interface.deleted}))
    assert unit.clause == (1,) and unit.blockers == ()
    assert not verify_cube(interface,replace(unit,clause=()))
    # Empty demand blocks admit a valid empty Hall clause, with no outside candidates.
    empty = solve_lazy(((),))
    assert empty.status == 'unsat' and empty.certificate['hall_cubes'][0]['clause'] == ()
    assert verify_lazy(((),),empty)
    # Missing complete-search proof branches are rejected.
    clauses = ((1,2),(1,-2),(-1,2),(-1,-2))
    status,_,proof,_ = parameter_dpll(clauses,(1,2))
    assert status == 'unsat' and read_parameter_refutation(clauses,(1,2),proof)[0]
    broken = deepcopy(proof)
    assert broken['kind'] == 'split'
    broken.pop('true')
    assert not read_parameter_refutation(clauses,(1,2),broken)[0]
    # Long unit chains use explicit stacks for both search and proof reading.
    long_units = tuple((v,) for v in range(1,1102))
    long_sat,_,_,long_sat_counts = parameter_dpll(long_units,range(1,1102))
    assert long_sat == 'sat'
    long_unsat,_,long_proof,long_unsat_counts = parameter_dpll(long_units+((-1101,),),range(1,1102))
    assert long_unsat == 'unsat'
    long_valid,long_proof_counts = read_parameter_refutation(long_units+((-1101,),),range(1,1102),long_proof)
    assert long_valid and long_proof_counts['proof_nodes'] == 1102
    # Parameter budgets are real computation limits and never imply UNSAT.
    assert solve_lazy(unit_source,max_parameter_nodes=0).status == 'unsupported'
    assert solve_lazy(unit_source,max_matching_queries=0).status == 'unsupported'
    bogus_model = solve_lazy(unit_source)
    bogus_model.values[1] = 1
    assert not verify_lazy(unit_source,bogus_model)

    # All exterior neighbors matter to exact fibers, including unowned atoms.
    unowned = ((2,3),(-1,-2),(-2,-3),(-1,-4))
    interface,_ = acquire_symbolic(unowned)
    p,q = acquire_profile(interface,(3,)),acquire_profile(interface,(1,3))
    assert p.covered_blocks == q.covered_blocks and not equivalent(p,q)
    actual = models(unowned,interface.atoms)
    counts = [sum(all(w[s] == (s in state.selected) for s in interface.deleted) for w in actual) for state in (p,q)]
    assert counts == [2,1]
    # A terminal profile is not a transition congruence: later-D conflicts matter.
    prefix = ((1,2),(3,4),(-1,-2),(-2,-3))
    interface,_ = acquire_symbolic(prefix)
    assert equivalent(acquire_profile(interface,(1,)),acquire_profile(interface,(2,)))
    assert acquire_profile(interface,(1,3)).safe and not acquire_profile(interface,(2,3)).safe
    assert not verify_profile(interface,replace(acquire_profile(interface,(2,)),safe=False))
    assert not verify_profile(replace(interface,blocks=((1,3),(2,4))),acquire_profile(interface,(2,)))

    profile_counts = []
    for m in (1,2,3,4):
        formula = many_profile_family(m)
        interface,_ = acquire_symbolic(formula)
        assert len(interface.deleted) == 3*m and len(incidence_components(formula)) == 1
        keys = set()
        for bits in product((False,True),repeat=3*m):
            selected = (v for v,value in zip(interface.deleted,bits) if value)
            profile = acquire_profile(interface,selected)
            if profile.safe:
                assert profile.forbidden_outside == ()
                keys.add(profile.key())
        assert len(keys) == 1 << m
        profile_counts.append({'m':m,'source_atoms':4*m,'source_symbols':sum(len(c)+1 for c in formula),
                               'parameters':3*m,'safe_terminal_profiles':len(keys),
                               'reference_assignments_enumerated':1 << (3*m)})

    # Actual arbitrary-CNF translation -> exact reduced source -> lazy solver -> original witness.
    from universal_solver import construct,reduce_constructed_target,lift_reduced,reconstruct,independent_sat
    literals = (1,-1,2,-2)
    clauses = [()]+[c for length in (1,2) for c in product(literals,repeat=length)]
    formulas = [()]+[(c,) for c in clauses]+[(a,b) for a in clauses for b in clauses]
    translated = Counter()
    for formula in formulas:
        reduced = reduce_constructed_target(construct(formula))
        outcome = solve_lazy(reduced.formula)
        assert (outcome.status == 'sat') == independent_sat(formula)
        assert verify_lazy(reduced.formula,outcome)
        if outcome.status == 'sat':
            witness = reconstruct(reduced.target,lift_reduced(reduced,outcome.values))
            assert all(any(witness.get(abs(v),False) == (v>0) for v in clause) for clause in formula)
        translated['sources'] += 1
        translated[outcome.status] += 1

    larger = []
    for m in (1,4,16,64):
        formula = hall_unit_family(m)
        assert len(incidence_components(formula)) == 1
        assert all(len(clause) >= 2 for clause in formula)
        result = solve_lazy(formula)
        assert result.status == 'sat' and verify_lazy(formula,result)
        assert result.operations['parameters'] == 3*m
        assert result.operations['matching_queries'] == 2
        assert result.operations['learned_hall_cuts'] == 1
        assert tuple(result.certificate['hall_cubes'][0]['clause']) == (1,)
        larger.append({'m':m,'source_atoms':4*m+3,'source_symbols':sum(len(c)+1 for c in formula),
                       'incidence_components':1,'rejected_cube_size':1 << (3*m-1),
                       **result.operations})

    here = Path(__file__).parent
    dependency_paths = [here/'hall_learning.py',here/'pin_profiles.py',Path(__file__),
                        here.parents[1]/'matching_extension/theory/symbolic_matching.py',
                        here.parents[1]/'matching_extension/theory/modulator.py',
                        here.parents[1]/'matching_extension/compiler/acquired_matching.py',
                        here.parents[1]/'matching_extension/compiler/source_translation.py',
                        here.parents[1]/'matching_extension/compiler/universal_solver.py']
    receipt = {'status':'PASS','exhaustive_graph_partition_sources':dict(corpus),
               'pin_profile_semantics':dict(profiles),'generalized_cube_assignments_checked':generalized,
               'translated_CNF_sources':dict(translated),'hall_unit_family':larger,
               'terminal_profile_output_family':profile_counts,
               'long_parameter_chains':{'parameters':1101,'sat_search':long_sat_counts,
                                        'unsat_search':long_unsat_counts,'refutation_reader':long_proof_counts},
               'negative_controls':{'representative_only_cut_rejected':1,'missing_positive_pin_rejected':1,
                                    'malformed_cube_certificates_rejected':len(malformed),
                                    'missing_DPLL_branch_rejected':1,'nonboolean_source_model_rejected':1,
                                    'budget_overrun_unsupported':2,
                                    'unowned_exterior_count_breaker':counts,'prefix_congruence_breaker':True},
               'seconds':round(time.monotonic()-started,3),
               'source_sha256':{str(p.relative_to(here.parents[1])):hashlib.sha256(p.read_bytes()).hexdigest()
                                for p in dependency_paths},
               'scope':'Exact finite semantic and certificate checks. DPLL is explicit and counted. '
                       'Recorded operations are selected events, not a complete bit-machine clock. '
                       'No polynomial bound on all parameter search, learned clauses or profile acquisition.'}
    (here/'hall_learning_checks.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))


if __name__ == '__main__':
    main()
