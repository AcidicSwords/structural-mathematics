#!/usr/bin/env python3
"""Exact independent validation of source-driven modular discriminator acquisition.

A *second*, exhaustive row-semigroup oracle checks closure on small rings.
For the 20-switch puzzle, a direct sparse physical-state solver checks signed
noncommutative matrix products without invoking the HNF or Fourier compiler.
"""
from __future__ import annotations
import json, os, sys
from collections import deque
from itertools import product
from math import gcd, prod
from random import Random
from sympy import Matrix
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'src'))
# For local development, reuse the established wave solver; in the repository
# both modules reside together under src/.
from wave_coset import CosetObserver, sign
from discriminator_compiler import (
    compile_closure, compile_source_wave, invariant_factors, zero_orbit_count,
    pullback_word, source_pair_cancellation, sparse_physical_step,
    sparse_physical_observation, physical_representative,
)


def row_bfs(modulus, matrices, receiver):
    seen={tuple(int(z)%modulus for z in receiver)}
    q=deque(seen)
    while q:
        x=q.popleft()
        for A in matrices:
            r=tuple(sum(x[i]*int(A[i][j]) for i in range(len(x)))%modulus
                    for j in range(len(x)))
            if r not in seen:
                seen.add(r)
                q.append(r)
    return seen


def brute_behavior_classes(modulus, physical_rows, n):
    behaviors={}
    for state in product(range(modulus), repeat=n):
        profile=tuple(sum(a*b for a,b in zip(row,state))%modulus
                      for row in sorted(physical_rows))
        behaviors.setdefault(profile,[]).append(state)
    return behaviors


def dense_physical_word(state,m,word,operators):
    # Separate reference: this never calls the Fourier matrix compiler.
    x=dict(state)
    for a in word:
        x=sparse_physical_step(x,operators[a],m)
    return x


def actual_coset_row_for_impulse(obs, operators, word, y):
    x=physical_representative(obs,y)
    evolved=dense_physical_word({x:sign(obs.q&x)},obs.m,word,operators)
    return sparse_physical_observation(evolved,obs.q,obs.m)


def sample_source():
    k=20;m=16;q=(1<<19)|1
    p=(1<<1,1<<5,1<<10,1<<15)
    h=(1<<1)|(1<<2)
    g=(1<<5)|(1<<4)
    v=(1<<10)|(1<<8)
    w=(1<<15)|(1<<13)
    ops=[[(1,0,0),(2,p[0],h),(4,p[1],g),(8,p[2],v)],
         [(1,0,w),(2,p[0],g),(4,p[3],w),(8,p[2]^p[1],h)]]
    return k,m,q,ops


def run():
    rng=Random(20261204)
    out={}
    # Completely independent enumeration of all source observation rows, every
    # physical input, and the behavioral partition for small finite rings.
    cases=0;states=0; breaker_count=0; witnesses=[]
    for m in (2,3,4,6,8):
        for n in (1,2,3):
            if m**n>256: continue
            for case in range(9):
                matrices=[[[rng.randrange(m) for _ in range(n)] for _ in range(n)]
                          for _ in range(2)]
                receiver=[rng.randrange(m) for _ in range(n)]
                C=compile_closure(m,matrices,receiver)
                actual=row_bfs(m,matrices,receiver)
                count=len(brute_behavior_classes(m,actual,n))
                assert count==C.state_count
                # Test canonical encoding exhaustively; outputs and one-step
                # translations agree on every physical input.
                seen=set()
                for v in product(range(m),repeat=n):
                    seen.add(C.encode(v))
                    for ai,A in enumerate(C.operators):
                        target=tuple(sum(int(A[i,j])*v[j] for j in range(n))%m
                                     for i in range(n))
                        assert C.step(C.encode(v),ai)==C.encode(target)
                        assert C.evaluate(v,[ai])==C.output(target)
                assert len(seen)==C.state_count
                for i in range(n):
                    proposed=[tuple(int(j==i) for j in range(n))]
                    decision=C.breaker(proposed)
                    if not decision['sufficient']:
                        breaker_count+=1
                        state=decision['difference_state']
                        assert sum(proposed[0][j]*state[j] for j in range(n))%m==0
                        assert C.evaluate(state,decision['distinguishing_word'])==decision['observed_nonzero']
                        assert decision['observed_nonzero'] != 0
                        if len(witnesses)<3:
                            witnesses.append({'modulus':m,'dimension':n,
                                             'word':decision['distinguishing_word'],
                                             'difference':state,'separation':decision['observed_nonzero']})
                cases+=1;states+=m**n
    out['exhaustive_small_ring']={'cases':cases,'states_enumerated':states,
                                  'strict_breaker_certificates':breaker_count,
                                  'examples':witnesses}

    k,m,q,source=sample_source()
    obs,canon,C=compile_source_wave(k,m,q,source)
    assert obs.r==3
    assert C.state_count==128
    assert C.generators==3
    assert invariant_factors(C)==(1,)*5+(2,4,16)
    assert zero_orbit_count(C)==36
    # Independently enumerate the entire 128-state minimal quotient and all
    # 16^3 permissible linear combinations of the three acquired detectors.
    # This is a complete comparison of *zero patterns*, not a Burnside check.
    H=C.quotient_hnf
    states=list(product(*(range(int(H[j,j])) for j in range(C.n))))
    assert len(states)==C.state_count
    zero_signatures={}
    units=tuple(u for u in range(m) if gcd(u,m)==1)
    for v in states:
        assert C.encode(v)==v
        profile=tuple(sum(a*b for a,b in zip(row,v))%m for row in C.witness_rows)
        # Unique finite 'absence signature' of this state under every
        # linear superposition of the actual word receiver outputs.
        signature=0
        for j,t in enumerate(product(range(m),repeat=len(C.witness_rows))):
            if sum(a*b for a,b in zip(t,profile))%m == 0:
                signature |= 1<<j
        orbit=min(tuple(u*x%m for x in profile) for u in units)
        zero_signatures.setdefault(orbit,signature)
        assert zero_signatures[orbit]==signature
    assert len(zero_signatures)==zero_orbit_count(C)==36
    assert len(set(zero_signatures.values()))==36
    assert obs.cardinality==(1<<20)
    bad=C.breaker([C.receiver])
    assert bad['observed_nonzero']==4
    # Recover one genuinely physical difference of source amplitudes from
    # the HNF witness. Check both candidate equality and full failure directly.
    physical={}
    for y,z in enumerate(bad['difference_state']):
        if z:
            x=physical_representative(obs,y)
            physical[x]=z*sign(obs.q&x)%m
    assert sparse_physical_observation(physical,q,m)==0
    changed=dense_physical_word(physical,m,bad['distinguishing_word'],source)
    assert sparse_physical_observation(changed,q,m)==bad['observed_nonzero']

    # Test physical sparse operator action against acquired smallest quotient
    # across a variety of genuinely noncommuting chronological words.
    for length in (0,1,2,3,7,13,35,72):
        for case in range(10):
            word=[rng.randrange(len(source)) for _ in range(length)]
            for t in range(5):
                y=rng.randrange(1<<obs.r)
                assert pullback_word(C,word)[y]==actual_coset_row_for_impulse(obs,source,word,y)
            for t in range(3):
                v=[rng.randrange(m) for _ in range(C.n)]
                encoded=C.encode(v)
                for a in word:encoded=C.step(encoded,a)
                assert C.output(encoded)==sum(x*y for x,y in zip(pullback_word(C,word),v))%m

    # Strictly noncommutative source: AB != BA modulo16.
    A,B=C.operators
    assert any(int(v)%m for v in A*B-B*A)
    # A million-input, 2^40-ordered-pair cancellation puzzle. The complete
    # answer is a finite histogram of 16 initial phase classes, not enumeration
    # of 4^72 operation paths for each initial pair.
    wrng=Random(2)
    program=tuple(wrng.randrange(2) for _ in range(72))
    result=source_pair_cancellation(obs,C,program)
    assert sum(result['amplitudes'].values())==1<<20
    assert 0<result['zero_ordered_pairs']<(1<<40)
    assert len(set(result['wave_row']))>=2
    for i in range(60):
        x=rng.randrange(1<<k)
        u=dense_physical_word({x:1},m,program,source)
        actual=sparse_physical_observation(u,q,m)
        prediction=sign(q&x)*result['wave_row'][obs.project(x)]%m
        assert actual==prediction
        y=rng.randrange(1<<k)
        v=dense_physical_word({y:1},m,program,source)
        actual2=sparse_physical_observation(v,q,m)
        assert ((actual+actual2)%m==0)==((prediction+sign(q&y)*result['wave_row'][obs.project(y)])%m==0)

    # Independent complete-pair oracle at a small physical dimension, with
    # receiver sign independent from phase span (the subtle fiber case).
    small_k=6;small_q=1<<5
    # Small independent masks keep the same high-valuation pattern.
    p=(1,2,4,8)
    small_source=[[(1,0,0),(2,p[0],1),(4,p[1],2),(8,p[2],4)],
                  [(1,0,16),(2,p[0],2),(4,p[3],16),(8,p[2]^p[1],1)]]
    small_obs,_,small_C=compile_source_wave(small_k,m,small_q,small_source)
    assert small_obs.r==3
    small_words=[[0,1,0,1],[0,0,1,0,1,1,0],[1,1,0,0,1,0,0,1]]
    small_cases=[]
    for word in small_words:
        info=source_pair_cancellation(small_obs,small_C,word)
        actual=[]
        for x in range(1<<small_k):
            evolved=dense_physical_word({x:1},m,word,small_source)
            actual.append(sparse_physical_observation(evolved,small_q,m))
        brute=sum(1 for x in actual for y in actual if (x+y)%m==0)
        assert brute==info['zero_ordered_pairs']
        small_cases.append({'length':len(word),'exact_zero_pairs':brute})

    # Explicit seven-bit behavioral realization, independent of the HNF chart.
    c0=C.receiver
    cA=tuple(int(z)%16 for z in (Matrix([list(c0)])*A))
    cB=tuple(int(z)%16 for z in (Matrix([list(c0)])*B))
    drow=tuple((cA[i]-11*c0[i])%16 for i in range(C.n))
    erow=tuple((cA[i]+cB[i]-18*c0[i])%16 for i in range(C.n))
    assert all(x%4==0 for x in drow) and all(x%8==0 for x in erow)

    def explicit_code(v):
        return (sum(v)%16,
                sum((drow[i]//4)*v[i] for i in range(C.n))%4,
                sum((erow[i]//8)*v[i] for i in range(C.n))%2)

    def explicit_A(code):
        s,t,z=code
        return ((11*s+4*t)%16,(2*s+3*t)%4,z)

    def explicit_B(code):
        s,t,z=code
        return ((7*s+12*t+8*z)%16,(3*t)%4,(s+z)%2)

    def lift_code(s,t,z):
        # e2 -> (1,0,0), e6-e2 -> (0,1,0), e3-e2 -> (0,0,1)
        v=[0]*C.n
        v[2]=(s-t-z)%16
        v[6]=t
        v[3]=z
        return tuple(v)

    for s0,t0,z0 in product(range(16),range(4),range(2)):
        desired=(s0,t0,z0)
        v=lift_code(*desired)
        assert explicit_code(v)==desired
        for i,T in enumerate(C.operators):
            w=[sum(int(T[j,l])*v[l] for l in range(C.n))%16 for j in range(C.n)]
            assert explicit_code(w)==(explicit_A(desired) if i==0 else explicit_B(desired))
        assert C.output(v)==s0
    assert explicit_A(explicit_B((1,0,0))) != explicit_B(explicit_A((1,0,0)))
    out['explicit_seven_bit_operator']={
        'all_code_states_verified':128,
        'direct_state_lift':{'base':2,'t_difference':[6,2],'z_difference':[3,2]},
        'A_rule':['(11s+4t) mod 16','(2s+3t) mod 4','z mod 2'],
        'B_rule':['(7s+12t+8z) mod 16','(3t) mod 4','(s+z) mod 2'],
        'source_detectors':[list(c0),list(drow),list(erow)],
        'noncommuting_on_minimal_chart':True
    }

    out['wave_discovery']={
        'physical_bits':(1<<k)*4,
        'physical_dimension':1<<k,'observed_phase_rank':obs.r,
        'syntactic_phase_rank':4,
        'full_coset_minimal_value_bits':20,
        'discovered_all_future_value_bits':7,
        'discovered_all_future_states':C.state_count,
        'zero_only_states_with_linear_superposition':zero_orbit_count(C),
        'zero_only_minimum_bits':(zero_orbit_count(C)-1).bit_length(),
        'cyclic_factors':[x for x in invariant_factors(C) if x>1],
        'actual_generating_words':C.witness_words,
        'operator_closure_checks':C.candidate_checks,
        'independent_source_breaker':bad,
        'noncommuting':True,
        'nominal_program_paths':4**len(program),
        'program_length':len(program),
        'final_wave_row':result['wave_row'],
        'initial_impulse_histogram':result['amplitudes'],
        'zero_ordered_initial_pairs':result['zero_ordered_pairs'],
        'possible_ordered_initial_pairs':result['total_ordered_pairs'],
        'small_fully_enumerated_pairs':small_cases,
        'physical_sparse_oracles_checked':60
    }
    return out

if __name__=='__main__':
    result=run()
    path=ROOT/'evidence'/'discriminator_compiler.json'
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(result,indent=2,sort_keys=True),encoding='utf8')
    print(json.dumps(result,indent=2,sort_keys=True))