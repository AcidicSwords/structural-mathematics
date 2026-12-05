#!/usr/bin/env python3
"""Independent exact checks of the graded modular Walsh-response calculus."""
from __future__ import annotations
import json
import os
import random
import sys
import time
from itertools import combinations

ROOT = os.path.dirname(os.path.dirname(__file__))
sys.path.insert(0, os.path.join(ROOT, 'src'))
from graded_wave_calculus import (
    Grade, physical_operator, physical_char, weyl_word_oracle,
    full_character_profile_size,
)


def test_exhaustive_two_bit_quotient():
    """Enumerate every physical state and every single Weyl monomial over Z/4.

    There are 4^4=256 physical states but exactly 2^4=16 distinct
    complete Walsh-response profiles, all captured by four graded bits.
    """
    from itertools import product
    g=Grade(2,2)
    code_to_profile={}
    profile_to_code={}
    checks=0
    for digits in product(range(4), repeat=4):
        v=list(digits)
        code=g.from_dense(v)
        ctuple=tuple(code[s] for s in g.basis)
        profile=tuple(physical_char(v,a,4) for a in range(g.n))
        assert tuple(g.character(code,a) for a in range(g.n))==profile
        assert code_to_profile.setdefault(ctuple,profile)==profile
        assert profile_to_code.setdefault(profile,ctuple)==ctuple
        for a in range(g.n):
            for h in range(g.n):
                transformed=g.operator(code,[(1,a,h)])
                reference=physical_operator(v,[(1,a,h)],4)
                assert tuple(g.character(transformed,q) for q in range(g.n))==tuple(
                    physical_char(reference,q,4) for q in range(g.n))
                checks+=1
    assert len(code_to_profile)==len(profile_to_code)==16
    return {'exhaustive_two_bit_quotient':{'states':256,'profiles':16,
             'exact_generator_transition_checks':checks,'modulus':4}}


def test_entire_profile_small():
    rng = random.Random(0xC0FFEE)
    cases = 0
    mode_updates = 0
    for k in range(1, 8):
        n = 1 << k
        for b in range(1, 6):
            for rep in range(9):
                g = Grade(k, b)
                mod = g.modulus
                physical = [rng.randrange(mod) for _ in range(n)]
                comp = g.from_dense(physical)
                assert all(g.character(comp, a) == physical_char(physical, a, mod)
                           for a in range(n))
                stages = rng.randint(2, 7)
                for _ in range(stages):
                    terms = [(rng.randrange(-5, 6), rng.randrange(n), rng.randrange(n))
                             for _ in range(3)]
                    physical = physical_operator(physical, terms, mod)
                    comp = g.operator(comp, terms)
                    assert all(g.character(comp, a) == physical_char(physical, a, mod)
                               for a in range(n)), (k,b,rep,terms)
                    mode_updates += 1
                cases += 1
    return {'full_profile_random_cases':cases,'random_operator_stages':mode_updates,
            'every_walsh_character_checked':True,'bit_precisions':[1,2,3,4,5],
            'dimension_range':[2,128]}


def test_strict_minimality_small():
    """Check every class's independent influence using impulse differences.

    Zeta coordinates m_S span all residues because the zeta matrix is integral
    unitriangular.  If removing any retained digit changes a Walsh observation,
    graded precision is necessary on the full unrestricted promise.
    """
    tests = 0
    for k in range(1, 5):
        g = Grade(k, 4)
        for s in g.basis:
            threshold = 1 << (g.b - s.bit_count() - 1)
            # Construct difference physical state with moment difference only at S:
            # inversion v_x=sum_{T superset x} (-1)^|T\x| m_T.
            moments = {t: int(t == s) * threshold for t in range(g.n)}
            physical = []
            for x in range(g.n):
                val = sum((-1) ** ((t ^ x).bit_count()) * moments[t]
                          for t in range(g.n) if (t & x) == x)
                physical.append(val % g.modulus)
            c = g.from_dense(physical)
            assert c[s] == threshold
            for t in g.basis:
                if t != s:
                    assert c[t] == 0
            observed = [physical_char(physical,a,g.modulus) for a in range(g.n)]
            assert any(z!=0 for z in observed), (k,s)
            tests += 1
    return {'independent_retained_high_bit_witnesses': tests}


def test_marked_degree_cut():
    """Noncommuting marked-word expansion truncated by the 2-adic budget."""
    rng = random.Random(21469)
    count=0
    for k in range(1,5):
        g=Grade(k,4)
        for _ in range(18):
            x0=rng.randrange(g.n)
            T=7
            stages=[]
            for _ in range(T):
                U=(1,rng.randrange(g.n),rng.randrange(g.n))
                B=(2,rng.randrange(g.n),rng.randrange(g.n))
                stages.append([U,B])
            # all 2^T paths, but retain only paths with marked count < b
            # because each marked term contributes one factor of 2.
            all_paths=[]
            truncated=[]
            for mask in range(1<<T):
                path=[stages[j][(mask>>j)&1] for j in range(T)]
                all_paths.append(path)
                if mask.bit_count()<g.b:
                    truncated.append(path)
            mod=g.modulus
            for q in (0,g.n-1,rng.randrange(g.n)):
                def word_response(path):
                    current=x0
                    amp=1
                    for w,a,h in path:
                        current^=h
                        amp=amp*w*(-1 if (a&current).bit_count()&1 else 1)
                    return amp*(-1 if (q&current).bit_count()&1 else 1)
                full=sum(map(word_response,all_paths))%mod
                cut=sum(map(word_response,truncated))%mod
                assert full==cut
                c=g.impulse(x0)
                for stage in stages:
                    c=g.operator(c,stage)
                assert cut==g.character(c,q)
                count+=1
    return {'independent_noncommuting_marked_degree_checks':count,
            'paths_per_case':2**7,'retained_paths_per_case':sum(__import__('math').comb(7,j) for j in range(4)),
            'precision_modulus':16}


def large_virtual_result():
    k,b,T=20,4,72
    g=Grade(k,b)
    rng=random.Random(4122026)
    x0=0x352A1
    modes=[0x12345,0xC00D0,0x00F10,0xAA201,0x10001]
    def stage():
        return [(1, rng.randrange(g.n),rng.randrange(g.n)),
                (2, rng.randrange(g.n),rng.randrange(g.n)),
                (4, rng.randrange(g.n),rng.randrange(g.n))]
    stages=[stage() for _ in range(T)]
    start=time.perf_counter()
    c=g.impulse(x0)
    for row in stages:
        c=g.operator(c,row)
    moment_time=time.perf_counter()-start
    actual={a:g.character(c,a) for a in modes}
    start=time.perf_counter()
    reference,stats=weyl_word_oracle(stages,b,x0,modes, max_terms=700_000)
    oracle_time=time.perf_counter()-start
    assert actual==reference,(actual,reference)
    return {'virtual_wave_observer':{
        **full_character_profile_size(k,b),
        'operator_stages':T,
        'terms_per_stage':3,
        'nominal_ternary_expansion':f'3^{T}',
        'queries':modes,
        'answers_mod16':actual,
        'independent_weyl_answers_mod16':reference,
        'moment_elapsed_seconds':round(moment_time,4),
        'independent_weyl_elapsed_seconds':round(oracle_time,4),
        'weyl_oracle':stats,
        'full_state_materialized':False,
    }}


def run():
    results={}
    for test in (test_exhaustive_two_bit_quotient,test_entire_profile_small,test_strict_minimality_small,test_marked_degree_cut,test_dense_observer_substitution,large_virtual_result):
        print('TEST',test.__name__,flush=True)
        results.update(test())
    print(json.dumps(results,sort_keys=True,indent=2))
    return results


def test_dense_observer_substitution():
    """Dense A=(I+J_H)(X_b+Z_a) and sparse M=X_b+Z_a.

    For n/2 divisible by 16, the difference J_H M is physically nonzero but
    Walsh-invisible modulo 16 under ALL Weyl continuations. Verified for
    complete Walsh profiles, including multiple-stage products.
    """
    rng=random.Random(16082026)
    checks=[]
    for k in (5,6,7):
        g=Grade(k,4)
        n=g.n
        a=b=1
        H=[h for h in range(n) if (a&h).bit_count()%2==0]
        assert len(H)==n//2
        # Translation convolution J_H sums over XOR shifts in H.
        def J(v):
            return [sum(v[x^h] for h in H)%g.modulus for x in range(n)]
        def M(v):
            return physical_operator(v, [(1,0,b),(1,a,0)],g.modulus)
        def A(v):
            y=M(v)
            z=J(y)
            return [(yy+zz)%g.modulus for yy,zz in zip(y,z)]
        # Every entry nonzero while J_H M is not a zero physical operator.
        for y in range(n):
            impulse=[int(i==y) for i in range(n)]
            col=A(impulse)
            assert all(v!=0 for v in col), (k,y)
        seed=[0]*n
        seed[0]=1
        assert A(seed)!=M(seed)
        # The Weyl proxy's moments are exactly the dense actual moments:
        # J_H contributes zero to every modulo-16 Walsh response.
        profile_trials=0
        for _ in range(5):
            physical=[rng.randrange(g.modulus) for _ in range(n)]
            cm=g.from_dense(physical)
            for t in range(9):
                physical=A(physical)
                cm=g.operator(cm,[(1,0,b),(1,a,0)])
                assert all(g.character(cm,q)==physical_char(physical,q,g.modulus)
                           for q in range(n)),(k,t)
                profile_trials+=1
        checks.append({'dimension':n,'nonzero_dense_entries':n*n,
                       'exact_walsh_profile_trials':profile_trials,
                       'operator_substitution':'(I+J_H)(X+Z) ~ X+Z, all Walsh profiles mod16'})
    return {'dense_physical_vs_modular_wave_quotient':checks}

if __name__ == '__main__':
    out = run()
    with open(os.path.join(ROOT, 'evidence', 'graded_wave.json'), 'w') as f:
        json.dump(out, f, indent=2, sort_keys=True)