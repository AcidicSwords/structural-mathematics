"""Independent semantic review and a source family with incomparable signatures."""
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from profile_frontier import acquire_frontier,solve_source,verify_frontier,verify_frontier_result,can_replace,State
from hall_learning import acquire_symbolic
from test_hall_learning import models,many_profile_family
from test_theory import partitions
from modulator import incidence_components
from acquired_matching import satisfies
from compiler_frontier import (CompiledResult, solve_reduced, verify_reduced,
                               solve_cnf, verify_result)
from parameter_elimination import pure_eliminate, validate_pure_trace
from universal_solver import construct, reduce_constructed_target
from pin_profiles import acquire_profile


def incomparable_family(m, middle_special=False):
    """Every special pin's coverage benefit has its own exterior blocking cost."""
    blocks, edges = [], [(v,v+1) for v in range(1,3*m)]
    for j in range(m):
        s,t,r = ((3*j+2,3*j+1,3*j+3) if middle_special else
                 (3*j+1,3*j+2,3*j+3))
        z,q,p,u,w = tuple(3*m+5*j+offset for offset in range(1,6))
        blocks.extend([(s,z),(t,q),(r,p),(u,w)])
        edges.append((s,u))
    return tuple(blocks)+tuple((-a,-b) for a,b in edges)


def main():
    sources = sat = unsat = 0
    for n in range(5):
        pairs = tuple(combinations(range(1,n+1),2))
        for blocks in partitions(n):
            for mask in range(1 << len(pairs)):
                formula = blocks+tuple((-a,-b) for j,(a,b) in enumerate(pairs) if mask&(1<<j))
                interface,_ = acquire_symbolic(formula)
                outcome = solve_source(formula)
                assert verify_frontier_result(interface,outcome)
                assert (outcome.status == 'sat') == bool(models(formula,interface.atoms))
                sources += 1
                sat += outcome.status == 'sat'
                unsat += outcome.status == 'unsat'
    assert (sources,sat,unsat) == (1006,585,421)

    collapsed=[]
    for m in (1,2,4,8,16,32,64):
        formula = many_profile_family(m)
        interface,_ = acquire_symbolic(formula)
        frontier = acquire_frontier(formula,interface.deleted)
        assert verify_frontier(frontier)
        for j in range(m):
            before = State((1<<j)-1,0,0)
            covered = State((1<<(j+1))-1,0,0)
            assert set(frontier.layers[3*j]) == {before}
            assert set(frontier.layers[3*j+1]) == {before,State((1<<(j+1))-1,1<<(3*j+1),0)}
            assert set(frontier.layers[3*j+2]) == {covered}
            assert set(frontier.layers[3*j+3]) == {covered}
        assert frontier.operations['retained_states'] == 4*m+1
        assert frontier.operations['transitions'] == 7*m
        assert frontier.operations['candidate_states'] == 7*m-1
        assert frontier.operations['dominance_comparisons'] == 18*m-3
        collapsed.append({'m':m,**frontier.operations,'full_terminal_profiles':1<<m})

    barriers=[]
    for m in range(1,9):
        formula = incomparable_family(m)
        interface,_ = acquire_symbolic(formula)
        assert interface.deleted == tuple(range(1,3*m+1))
        assert len(interface.atoms)==8*m and sum(len(c)+1 for c in formula)==24*m-3
        assert len(incidence_components(formula))==1
        frontier=acquire_frontier(formula,interface.deleted)
        assert verify_frontier(frontier)
        final=frontier.layers[-1]
        signatures=set()
        for state in final:
            coverage=tuple(bool(state.covered & (1<<(4*j))) for j in range(m))
            blocked=tuple(bool(state.outside_blocked & (1<<(5*j+3))) for j in range(m))
            assert coverage==blocked
            signatures.add(coverage)
        # Each signature has an independently constructed source model and a
        # retained dominating state. Distinct signatures cannot dominate one another.
        for bits in product((False,True),repeat=m):
            source_model={v: v>3*m for v in interface.atoms}
            chosen=0
            for j,take in enumerate(bits):
                if take:
                    source_model[3*j+1]=True
                    source_model[3*m+5*j+4]=False
                    chosen |= 1<<j
            assert satisfies(formula,source_model)
            state=State(sum((1<<(4*j)) for j,take in enumerate(bits) if take),0,
                        sum((1<<(5*j+3)) for j,take in enumerate(bits) if take))
            assert any(can_replace(state,other) for other in final)
        assert len(signatures)==1<<m and len(final)>=1<<m
        pure = pure_eliminate(formula)
        assert validate_pure_trace(pure) and not pure.residual
        processed = solve_reduced(formula)
        assert processed.status == 'sat' and verify_reduced(formula,processed)
        assert processed.operations['retained_states'] == 0
        assert processed.operations['matching_calls'] == 0
        translated_operations = None
        if m <= 4:
            translated = solve_cnf(formula)
            assert translated.status == 'sat' and verify_result(formula,translated)
            assert translated.operations['retained_states'] == 0
            translated_operations = translated.operations
        barriers.append({'m':m,'atoms':8*m,'source_symbols':24*m-3,
                         'terminal_signature_lower_bound':1<<m,
                         'actual_terminal_width':len(final),**frontier.operations,
                         'after_pure_preprocessing':processed.operations,
                         'through_actual_CNF_translation_small_only':translated_operations})

    # In the middle-special variant every special has degree three. Its actual
    # occurrence core contains a deleted positive center and an exterior negative
    # leaf. Those source-derived coordinates preserve the incompatible signature.
    # No exponential frontier is acquired for this translated family.
    translated_barriers = []
    for m in range(1,5):
        formula = incomparable_family(m, middle_special=True)
        reduced = reduce_constructed_target(construct(formula))
        interface,_ = acquire_symbolic(reduced.formula)
        assert len(interface.atoms) == 16*m-2
        assert len(interface.deleted) == 9*m-6
        features = []
        for j in range(m):
            special = 3*j+2
            positive = [i+1 for i,(_,lit) in enumerate(reduced.occurrences)
                        if lit == special]
            negative = [i+1 for i,(_,lit) in enumerate(reduced.occurrences)
                        if lit == -special]
            outside = [v for v in negative if v not in interface.deleted]
            assert len(positive) == 1 and positive[0] in interface.deleted
            assert len(negative) == 3 and len(outside) == 1
            features.append((4*j,positive[0],outside[0]))
        for bits in product((False,True),repeat=m):
            values = {v: v>3*m for v in range(1,8*m+1)}
            for j,take in enumerate(bits):
                values[3*j+2] = take
                values[3*m+5*j+4] = False
            assert satisfies(formula,values)
            occurrence_values = {i+1:values[abs(lit)] == (lit > 0)
                                 for i,(_,lit) in enumerate(reduced.occurrences)}
            assert satisfies(reduced.formula,occurrence_values)
            profile = acquire_profile(interface,tuple(v for v in interface.deleted
                                                       if occurrence_values[v]))
            assert profile.safe
            assert tuple(block in profile.covered_blocks for block,_,_ in features) == bits
            assert tuple(v in profile.forbidden_outside for _,_,v in features) == bits
        processed = solve_cnf(formula)
        assert processed.status == 'sat' and verify_result(formula,processed)
        assert processed.operations['retained_states'] == 0
        translated_barriers.append({'m':m,'source_atoms':8*m,'source_symbols':24*m-3,
                                    'reduced_atoms':len(interface.atoms),
                                    'acquired_pins':len(interface.deleted),
                                    'checked_signature_models':1<<m,
                                    'signature_features_block_center_outside_leaf':features,
                                    'frontier_acquired_for_this_check':False,
                                    'after_pure_preprocessing':processed.operations})

    # A valid pure trace of a strengthened source is not a certificate for the
    # requested source. The compiler reader must enforce its exact source binding.
    formula = incomparable_family(1)
    hidden = pure_eliminate(formula,continuation=((),))
    assert validate_pure_trace(hidden) and hidden.residual == ((),)
    forged = CompiledResult('unsat',certificate={'kind':'empty-clause','pure_trace':hidden})
    assert not verify_reduced(formula,forged)

    fixture = {'scope':'Explicit small source fixtures for the written all-m antichain proof.',
               'm':4,'first_special_source':incomparable_family(4),
               'middle_special_source':incomparable_family(4,middle_special=True)}
    fixture_path = HERE/'frontier_antichain_fixture.json'
    fixture_path.write_text(json.dumps(fixture,indent=2)+'\n')
    receipt={'status':'PASS','independent_graph_partition_sources':sources,'sat':sat,'unsat':unsat,
             'collapsed_profile_family':collapsed,'incomparable_signature_family':barriers,
             'actual_occurrence_core_signatures_small_only':translated_barriers,
             'hidden_continuation_unsat_trace_rejected':True,
             'source_sha256':{str(p.relative_to(HERE.parent)):hashlib.sha256(p.read_bytes()).hexdigest()
                              for p in (Path(__file__),HERE.parent/'profile_frontier.py',
                                        HERE.parent/'profile_dp.py',HERE.parent/'compiler_frontier.py',
                                        HERE.parent/'boundary'/'parameter_elimination.py',fixture_path)},
             'scope':'Independent finite checks and exact source-family invariants. The incomparable '
                     'family rules out a universal polynomial width bound for this specific raw frontier. '
                     'Both variants collapse under the actual pure preprocessor. The occurrence-core '
                     'check acquires only source coordinates and 2^m witnesses for m<=4, not its frontier. '
                     'These are not SAT runtime lower bounds.'}
    (HERE/'frontier_review_checks.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))


if __name__=='__main__':
    main()
