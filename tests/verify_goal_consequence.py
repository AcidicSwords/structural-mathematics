#!/usr/bin/env python3
"""Independent finite tests for goal slicing and certified cost lower bounds.

Uses the original research_calculus source when run inside structural-mathematics.
The independent oracle below is cardinality-ordered, not the implemented Dijkstra.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import asdict
import hashlib
from itertools import combinations
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
import research_calculus as rc
from goal_consequence import (slice_for_goal, sliced_minimum_plan,
    frontier_cut_packing, greedy_cut_packing, verify_cut_proof,
    minimum_cut_hitting_cost, cut_potential, minimal_paid_cuts,
    admitted, forward_closure, closed_obstruction, verify_closed_obstruction)


def sha(s): return hashlib.sha256(s.encode()).hexdigest()


def problem(rules, seed=('seed',), all_facts=()):
    names=set(seed)|set(all_facts)
    for name, prem, concl, price, *rest in rules:
        names |= set(prem)|{concl}
    return rc.Problem((rc.Source('symbolic',sha('synthetic-conditional-rule-contract')),),
        tuple(rc.Fact(x,'symbolic',sha('named '+x),('symbolic',),('DEMO.01',)) for x in names),
        tuple(rc.Rule(name,tuple(prem),concl,price,('symbolic',),('DEMO.01',),
              rest[0] if rest else 'admitted') for name,prem,concl,price,*rest in rules), tuple(seed))


def independent_exhaustive_optimum(p,target):
    """Exact finite subset DP, enumerating all fact subsets, not the planned search."""
    ids=[f.id for f in p.facts]
    n=len(ids)
    if n>11:raise ValueError('oracle is intentionally small')
    bit={f:1<<i for i,f in enumerate(ids)}
    start=sum(bit[x] for x in p.initial_facts)
    d={start:0}
    r=[(sum(bit[x] for x in a.premises),bit[a.conclusion],a.cost) for a in admitted(p)]
    for size in range(n+1):
        for state in range(1<<n):
            if state.bit_count()!=size or state not in d:continue
            for prem,out,cost in r:
                if state & prem == prem and not state & out:
                    ns=state|out
                    d[ns]=min(d.get(ns,10**18),d[state]+cost)
    final=[val for s,val in d.items() if s&bit[target]]
    return min(final) if final else None


def shared_problem(irrelevant=0,seed=("seed",)):
    rules=[('direct_a',('seed',),'a',4),('direct_b',('seed',),'b',4),
           ('shared',('seed',),'h',5),('reuse_a',('h',),'a',0),
           ('reuse_b',('h',),'b',0),('finish',('a','b'),'goal',0),
           ('proposed_unchecked',('seed',),'goal',0,'candidate')]
    for i in range(irrelevant):
        rules.append((f'distractor_{i}',('seed',),f'junk_{i}',0))
    return problem(rules,seed=seed)


def triangle_problem():
    r=[]
    for name, pair in (('ab','ab'),('ac','ac'),('bc','bc')):
        r.append((f'buy_{name}',('seed',),name,1))
        for v in pair:
            r.append((f'grant_{name}_{v}',(name,),v,0))
    r.append(('goal',('a','b','c'),'target',0))
    return problem(r)


def actual_rules_costs(p):
    return {r.id:r.cost for r in admitted(p)}


def exhaustive_bellman_check(p,proof,limit=6):
    facts=[f.id for f in p.facts]
    if len(facts)>limit: return 0
    checked=0
    for mask in range(1<<len(facts)):
        state=frozenset(f for i,f in enumerate(facts) if mask>>i & 1)
        before=cut_potential(p,proof,state)
        if proof.target in state:assert before==0
        for a in admitted(p):
            if set(a.premises)<=state:
                after=cut_potential(p,proof,state|{a.conclusion})
                assert before <= a.cost + after, ('bellman inequality failed',a,state,before,after)
                checked +=1
    return checked


def run():
    results={}
    # Concrete shared subproof: independent subgoal optima add to 8 but shareable route costs 5.
    p=shared_problem(irrelevant=18)
    sl=slice_for_goal(p,'goal')
    assert sl.reachable and len(sl.backward)==5 and len(sl.rules)==6
    best=sliced_minimum_plan(p,'goal')
    assert best.status=='found' and best.plan.total_cost==5
    lower=greedy_cut_packing(p,'goal')
    assert lower.lower_bound==5 and verify_cut_proof(p,lower,best.plan)
    assert minimum_cut_hitting_cost(p,"goal",minimal_paid_cuts(p,"goal"))==5
    direct=rc.minimum_plan(p,'goal',max_expanded_states=2000)
    assert direct.status=='unresolved',direct
    # Verify every source is still admitted, no candidate rule was used.
    assert all(app.rule_id!='proposed_unchecked' for app in best.plan.applications)
    results['shared']={'whole_fact_count':len(p.facts),'backward_fact_count':len(sl.backward),
        'forward_fact_count':len(sl.forward),'relevant_fact_count':len(sl.relevant),
        'min_cost':best.plan.total_cost,'plan_rule_ids':[a.rule_id for a in best.plan.applications],
        'slotted_search_expanded':best.expanded,'unreduced_search_status':direct.status,
        'unreduced_search_expansion_cap':direct.expanded_states,
        'cut_weights':[c.weight for c in lower.cuts],
        'cut_actions':[list(c.rule_ids) for c in lower.cuts],
        'proof_verified':verify_cut_proof(p,lower,best.plan)}
    # Local tightness is not sufficient: direct_b is tight for a loose potential
    # at its successor, but no tight continuation to the target exists.
    at_start=cut_potential(p,lower,{'seed'})
    after_b=cut_potential(p,lower,{'seed','b'})
    assert at_start==5 and after_b==1 and at_start == 4+after_b
    results['tightness_breaker']={'start_lower_bound':at_start,
        'price_direct_b':4,'lower_bound_after_direct_b':after_b,
        'true_remaining_minimum_after_direct_b':4,
        'conclusion':'locally tight step is not a globally optimal prefix without a tight goal continuation'}
    # Source update: new admitted initial fact changes the best route and cuts.
    updated=shared_problem(irrelevant=18,seed=('seed','a'))
    new_plan=sliced_minimum_plan(updated,'goal')
    new_proof=greedy_cut_packing(updated,'goal')
    assert new_plan.status=='found' and new_plan.plan.total_cost==4
    assert new_proof.lower_bound==4 and verify_cut_proof(updated,new_proof,new_plan.plan)
    results['new_information']={'added_source_fact':'a', 'old_minimum':5,
        'new_minimum':new_plan.plan.total_cost,
        'new_cut_bound':new_proof.lower_bound,
        'plan':[a.rule_id for a in new_plan.plan.applications],
        'expanded':new_plan.expanded}
    free_h=shared_problem(irrelevant=18,seed=('seed','h'))
    free_plan=sliced_minimum_plan(free_h,'goal')
    assert free_plan.status=='found' and free_plan.plan.total_cost==0
    free_junk=shared_problem(irrelevant=18,seed=('seed','junk_0'))
    junk_plan=sliced_minimum_plan(free_junk,'goal')
    assert junk_plan.status=='found' and junk_plan.plan.total_cost==5
    results['information_value']={'original_cost':5,
        'new_relevant_fact_h_cost':free_plan.plan.total_cost,
        'new_irrelevant_fact_junk_0_cost':junk_plan.plan.total_cost,
        'relevant_fact_value':5,'irrelevant_fact_value':0}
    # An explicit inductive-invariant certificate for each unavoidable action cut.
    for cut in lower.cuts:
        z=closed_obstruction(p,'goal',cut.rule_ids)
        assert z is not None and verify_closed_obstruction(p,z)
    z=closed_obstruction(p,'goal')
    assert z is None   # full source permits goal
    # Triangle: pair actions share coverage; sum of cut prices is not automatically tight.
    t=triangle_problem()
    got=sliced_minimum_plan(t,'target')
    assert got.status=='found' and got.plan.total_cost==2
    cuts=minimal_paid_cuts(t,'target')
    assert len(cuts)==3, cuts
    g=greedy_cut_packing(t,'target',cuts)
    assert g.lower_bound==1 and verify_cut_proof(t,g,got.plan)
    # Three cuts are jointly stronger than separately packed cut prices.
    for cut in cuts:
        assert 'target' not in forward_closure(t.initial_facts,
                 (r for r in admitted(t) if r.id not in cut))
    min_hit=minimum_cut_hitting_cost(t,'target',cuts)
    assert min_hit==2
    results['triangle']={'min_plan_cost':2,'separate_min_cuts':cuts,
                          'greedy_packed_cut_bound':g.lower_bound,
                          'exact_minimum_cut_hitting_price':min_hit,
                          'fractional_cover_counterexample': 'three half-unit cuts give only 1.5'}
    # Random finite systems, independent exhaustive all-states oracle.
    rng=random.Random(20261204)
    solved=0;unreachable=0;bellman=0;cuts_checked=0
    examples=[]
    for trial in range(140):
        size=rng.randrange(3,8)
        facts=['seed']+[f'f{i}' for i in range(size-1)]
        actions=[]
        for j in range(rng.randint(size-2,size+3)):
            concl=rng.choice(facts[1:]); ps=tuple(rng.sample(facts,rng.randint(0,min(2,size))))
            actions.append((f'R{j}',ps,concl,rng.randrange(0,6)))
        # Candidate short-circuit must be excluded.
        actions.append((f'candidate_{trial}',('seed',),facts[-1],0,'candidate'))
        x=problem(actions,all_facts=facts)
        optimum=independent_exhaustive_optimum(x,facts[-1])
        solved_plan=sliced_minimum_plan(x,facts[-1])
        assert (None if solved_plan.plan is None else solved_plan.plan.total_cost)==optimum,trial
        if optimum is None:
            unreachable+=1
            assert solved_plan.status=='unreachable_in_palette'
        else:
            solved+=1
            assert solved_plan.status=='found'
            proof=frontier_cut_packing(x,facts[-1])
            assert verify_cut_proof(x,proof,solved_plan.plan)
            assert proof.lower_bound<=optimum
            cuts_checked+=len(proof.cuts)
            if trial<12:
                bellman+=exhaustive_bellman_check(x,proof,limit=7)
            if len(examples)<5:
                examples.append({'trial':trial,'facts':size,'plan_cost':optimum,
                                 'cut_bound':proof.lower_bound,'slice':len(solved_plan.slice.relevant)})
    results['random_exhaustive']={'seed':20261204,'cases':140,'solvable':solved,
        'unreachable':unreachable,'cut_certificates':cuts_checked,'bellman_checks':bellman,
        'examples':examples}
    # In an unattainable source, forward closure itself is a complete impossibility witness.
    impossible=problem([('blocked',('ghost',),'goal',3)],all_facts=('ghost',))
    assert not slice_for_goal(impossible,'goal').reachable
    assert sliced_minimum_plan(impossible,'goal').status=='unreachable_in_palette'
    cert=closed_obstruction(impossible,'goal')
    assert cert is not None and verify_closed_obstruction(impossible,cert)
    from goal_consequence import ClosedObstruction
    tamper=ClosedObstruction(cert.target, cert.omitted_rules, ())
    assert not verify_closed_obstruction(impossible,tamper)
    results['impossibility']={'forward_closed_facts':sorted(forward_closure(impossible.initial_facts,admitted(impossible))),
                              'target': 'goal','status':'unreachable_in_palette'}
    return results


if __name__=='__main__':
    output=run()
    print(json.dumps(output,sort_keys=True,indent=2))
    path=ROOT/'evidence'/'goal_consequence.json'
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(output,indent=2,sort_keys=True)+'\n')
