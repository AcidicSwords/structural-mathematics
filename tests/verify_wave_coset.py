#!/usr/bin/env python3
"""Reproducible independent checks of sharp goal-relative modular wave quotient."""
from __future__ import annotations
import itertools, json, os, sys, time
from collections import defaultdict
from math import gcd
from random import Random
sys.path.insert(0, os.path.join(os.path.dirname(__file__),'..','src'))
from wave_coset import CosetObserver, modes, sign, puzzle, puzzle_solve, physical_step, enumerate_paths_exact, independent


def reference_walsh(marginal:list[int], m:int, t:int)->int:
    return sum(sign(t&y)*w for y,w in enumerate(marginal))%m


def reference_path_all(obs:CosetObserver, rounds, x0):
    from itertools import product
    total=0; per_grade=defaultdict(int); path_count=0
    for path in product(*rounds):
        pos=x0; amp=1; marked=0
        for w,a,h in path:
            pos ^= h
            amp *= w*sign(a&pos)
            marked += (w!=1 or a!=0 or h!=0)
        contribution=amp*sign(obs.q&pos)
        per_grade[marked]+=contribution
        total+=contribution;path_count+=1
    return total%obs.m,path_count,{str(k):v%obs.m for k,v in sorted(per_grade.items())}


def run():
    start=time.perf_counter(); rng=Random(2026120418);checks=0
    tests={}
    # Entire physical r=2, modulus4 universe: no model assumption beyond discrete operator promise.
    ob=CosetObserver(2,4,0,(1,2))
    fibers=defaultdict(set)
    for v in itertools.product(range(4),repeat=4):
        c=ob.from_dense(list(v))
        prof=tuple(ob.direct_character(list(v),t) for t in range(4))
        assert ob.full_profile(c)==prof
        fibers[prof].add(tuple(c.get(i,0) for i in range(4)))
        checks+=1
    assert len(fibers)==ob.cardinality==16
    assert all(len(codes)==1 for codes in fibers.values())
    for v in itertools.product(range(4),repeat=4):
        v=list(v); c=ob.from_dense(v)
        for a in modes(ob.phase_basis):
            for h in range(4):
                terms=[(1,a,h)]
                expected=physical_step(v,terms,4)
                assert ob.step(c,terms)==ob.from_dense(expected)
                checks+=1
    tests['exhaustive']={'physical_vectors':4**4,'distinct_future_profiles':len(fibers),
                         'complete_generator_checks':4**4*4*4}

    # Random arbitrary-modulus quotient plus independent dense Fourier oracle.
    modulus_cases=[]
    for m in (3,4,5,8,12,16,25,48,121):
        ob=CosetObserver(5,m,0b10101,(0b00101,0b11010))
        samples=0
        for _ in range(90):
            u=[rng.randrange(-2*m,2*m) for _ in range(1<<ob.r)]
            c=ob.from_marginal(u)
            assert all(ob.character(c,t)==reference_walsh(u,m,t) for t in range(1<<ob.r))
            a=modes(ob.phase_basis)[rng.randrange(1<<ob.r)]
            h=rng.randrange(1<<ob.k)
            for p in range(1<<ob.r):
                input_prof=tuple(reference_walsh(u,m,t) for t in range(1<<ob.r))
                shifted=ob.profile_step(input_prof,[(1,a,h)])[p]
                via_code=ob.character(ob.step(c,[(1,a,h)]),p)
                assert shifted==via_code
            samples+=1;checks+=1
        modulus_cases.append({'m':m,'factors':list(ob.codes),'cardinality':ob.cardinality,'trials':samples})
    tests['arbitrary_modulus']=modulus_cases

    # Random full-state simulation; q often lies outside phase subgroup.
    full=0;steps=0
    for k in range(2,8):
        for _ in range(45):
            basis=[]
            while len(basis)<min(k,3):
                x=rng.randrange(1,1<<k)
                if independent(basis+[x]):basis.append(x)
            ob=CosetObserver(k,rng.choice([4,8,16,48]),rng.randrange(1<<k),tuple(basis))
            x=[rng.randrange(-10,11) for _ in range(1<<k)]
            c=ob.from_dense(x)
            assert ob.full_profile(c)==tuple(ob.direct_character(x,t) for t in range(1<<ob.r))
            for _ in range(1+rng.randrange(5)):
                terms=[(rng.choice([-3,-2,-1,1,2,3]),modes(ob.phase_basis)[rng.randrange(1<<ob.r)],rng.randrange(1<<k)) for z in range(3)]
                x=physical_step(x,terms,ob.m)
                c=ob.step(c,terms)
                assert c==ob.from_dense(x)
                assert ob.full_profile(c)==tuple(ob.direct_character(x,t) for t in range(1<<ob.r))
                steps+=1;checks+=1
            full+=1
    tests['physical_simulation']={'systems':full,'operator_stages':steps,'max_physical_dimension':128}

    # Real observer boundary: invisible to the subgroup, visible after forbidden extra phase.
    ob=CosetObserver(8,16,0b10100110,(3, 12, 48))
    y=next(y for y in range(1,ob.n) if ob.project(y)==0)
    v=[0]*ob.n
    v[0]=1
    v[y]=-sign(ob.q&y)
    assert all(z==0 for z in ob.full_profile(ob.from_dense(v)))
    outside=next(1<<j for j in range(ob.k) if y&(1<<j))
    assert outside not in modes(ob.phase_basis)
    after=physical_step(v,[(1,outside,0)],16)
    assert sum(sign(ob.q&x)*w for x,w in enumerate(after))%16==2
    tests['boundary_breaker']={'kernel_displacement':y,'outside_phase':outside,'formerly_hidden_character_observation':2}
    checks+=1

    # Prime-power vs composite modulus: a top-grade Möbius impulse.
    marginal=[(-1)**(4-y.bit_count()) for y in range(16)]
    ob16=CosetObserver(4,16,0,(1,2,4,8))
    ob48=CosetObserver(4,48,0,(1,2,4,8))
    assert all(ob16.character(ob16.from_marginal(marginal),t)==0 for t in range(16))
    assert ob48.character(ob48.from_marginal(marginal),15)==16
    assert all(ob48.character(ob48.from_marginal(marginal),t)==0 for t in range(15))
    tests['composite_modulus_breaker']={'marginal':marginal,'mod16_profile':'zero',
                                      'mod48_high_grade':16,'why':'odd factor 3 retains degree four'}
    checks+=1

    # Fully specified, hand-readable 4-bit signed-switch puzzle, 3^5=243 paths.
    ob_small=CosetObserver(4,16,0b1010,(0b0011,0b1100))
    stages_small=[[(1,0,0),(2,3,1),(2,12,4)],[(1,0,0),(2,15,2),(2,3,8)],
                  [(1,0,0),(2,12,3),(2,15,5)],[(1,0,0),(2,3,7),(2,12,9)],
                  [(1,0,0),(2,15,6),(2,3,10)]]
    ans,code,profile=puzzle_solve(ob_small,stages_small,5)
    independent_ans,count,grades=reference_path_all(ob_small,stages_small,5)
    assert ans==independent_ans==13 and count==243
    assert enumerate_paths_exact(ob_small,stages_small,5)[0]==13
    tests['small_puzzle']={'initial':5,'target_mask':10,'phase_basis':[3,12],
                           'stages':stages_small,'paths':243,'answer_mod16':13,
                           'final_code':code,'final_character_profile':profile,'marked_grade_contributions':grades}
    checks+=1

    # Scalable puzzle, no physical arrays; independently enumerate only 2-adically live paths.
    ob_big, stages_big=puzzle()
    assert (ob_big.k,ob_big.r,ob_big.m,len(stages_big))==(20,3,16,72)
    t=time.perf_counter()
    answer,code,profile=puzzle_solve(ob_big,stages_big)
    elapsed_goal=time.perf_counter()-t
    t=time.perf_counter()
    independent_ans,live_paths=enumerate_paths_exact(ob_big,stages_big)
    elapsed_enum=time.perf_counter()-t
    assert answer==independent_ans==5 and live_paths==487489
    assert ob_big.ideal_bits==20.0 and ob_big.cardinality==(1<<20)
    tests['large_puzzle']={'seed':20261204,'k':ob_big.k,'r':ob_big.r,'q':ob_big.q,
        'phase_basis':list(ob_big.phase_basis),'rounds':72,'choices_per_round':3,
        'nominal_paths':3**72,'paths_not_ruled_out_by_2_adic_degree':live_paths,
        'physical_state_bits':(1<<20)*4,'full_walsh_profile_minimal_bits':1584,
        'future_goal_coset_minimal_bits':20,'final_answer_mod16':answer,
        'final_code':code,'final_coset_profile':profile,
        'observer_seconds':round(elapsed_goal,4),'truncated_path_oracle_seconds':round(elapsed_enum,4)}
    checks+=1
    return {'tests':tests,'assertion_groups':checks,'elapsed_seconds':round(time.perf_counter()-start,3)}

if __name__=='__main__':
    data=run()
    path=os.path.join(os.path.dirname(__file__),'..','evidence_wave_coset.json')
    with open(path,'w') as f: json.dump(data,f,sort_keys=True,indent=2)
    print(json.dumps(data,indent=2,sort_keys=True))