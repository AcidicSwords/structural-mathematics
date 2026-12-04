#!/usr/bin/env python3
"""Independent exact tests of modular zero-observation reconstruction.

Three separate oracles: (a) enumerate all linear zero tests; (b) classify unit
orbits in the *attained* wave code; (c) check explicit generator certificates
and linear operator pullbacks against direct physical wave evolution.
"""
from __future__ import annotations
import json, os, sys, itertools
from collections import defaultdict
from math import gcd, prod
from random import Random
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'src'))
from wave_coset import CosetObserver, modes, puzzle, puzzle_solve, physical_step, enumerate_paths_exact
from null_observer import (
    units, zero_probe, scale_code, canonical_zero_code, zero_class_count, zero_class_bits,
    null_certificate, probe_pullback, probe_pullback_fast, pullback_program,
    zero_source_classes, find_physical_representative, projection_kernel_basis,
    dark_affine_fibers, zero_signature_exhaustive, prime_power
)


def verify_kernel_decomposition(v, m):
    cert=null_certificate(v,m)
    d=len(v)
    assert all(zero_probe(v,g,m) for g in cert.generators)
    for probe in itertools.product(range(m),repeat=d):
        iszero=zero_probe(v,probe,m)
        assert cert.evaluates_zero(probe)==iszero
        coeffs=cert.decompose(probe)
        assert (coeffs is not None)==iszero
        if coeffs is not None:
            reconstructed=tuple(sum(a*g[i] for a,g in zip(coeffs,cert.generators))%m for i in range(d))
            assert reconstructed==probe
    return len(cert.generators)


def run():
    out={}
    # Classical duality: all zero probes determine one unit orbit, including
    # nonprimitive and zero vectors. Full finite enumeration, not sampled.
    runs=[]
    for m in (3,4,8,12,16):
        n=2
        profiles=list(itertools.product(range(m),repeat=n))
        sig_groups=defaultdict(list)
        orbit_groups=defaultdict(list)
        for v in profiles:
            sig_groups[zero_signature_exhaustive(v,m)].append(v)
            orbit_groups[min(tuple(u*x%m for x in v) for u in units(m))].append(v)
        # All fibers agree; the equivalence is no more and no less than unit scaling.
        sig_sizes=sorted(tuple(sorted(v)) for v in sig_groups.values())
        orbit_sizes=sorted(tuple(sorted(v)) for v in orbit_groups.values())
        assert sig_sizes==orbit_sizes
        runs.append({'modulus':m,'vectors':len(profiles),'zero_classes':len(sig_groups),
                     'units':len(units(m))})
    out['all_zero_probes_versus_unit_orbits']=runs

    # Exhaustive test of *attained* Walsh image vs mixed-modulus unit orbit.
    orbit=[]
    for m,r in ((4,1),(4,2),(8,1),(16,1)):
        obs=CosetObserver(max(r,1),m,0,tuple(1<<i for i in range(r)))
        by_code={}
        for u in itertools.product(range(m),repeat=1<<r):
            c=obs.from_marginal(list(u))
            code=tuple(c.get(s,0) for s in obs.active)
            by_code[code]=obs.full_profile(c)
        assert len(by_code)==obs.cardinality
        groups=defaultdict(set)
        for code, profile in by_code.items():
            canon=min(tuple(z*u%obs.codes[s] for s,z in zip(obs.active,code)) for u in units(m))
            groups[canon].add(code)
        assert len(groups)==zero_class_count(obs)
        # Directly compare zero-profile equivalence against unit orbits.
        zero_groups=defaultdict(set)
        for code,profile in by_code.items():
            zero_groups[zero_signature_exhaustive(profile,m)].add(code)
        assert sorted(map(frozenset,groups.values()),key=lambda s:sorted(s))==sorted(map(frozenset,zero_groups.values()),key=lambda s:sorted(s))
        orbit.append({'modulus':m,'phase_rank':r,'value_classes':obs.cardinality,
                      'zero_classes':zero_class_count(obs),
                      'minimum_fixed_binary_bits':zero_class_bits(obs)})
    out['wave_projective_exhaustive']=orbit

    # Complete negative certificate for every vector over Z/16 of dimension 2.
    certificate_cases=0
    for v in itertools.product(range(16),repeat=2):
        verify_kernel_decomposition(v,16)
        certificate_cases+=1
    out['kernel_generator_certificates']={'exhaustive_vectors':certificate_cases,
          'probes_tested':certificate_cases*(16**2),'all_linear_relations_reconstructed':True}

    # Destructive interference: individual readings do not distinguish states,
    # but an intentionally constructed zero *does* distinguish them.
    obs=CosetObserver(1,16,0,(1,))
    a=obs.full_profile(obs.from_dense([4,14]))
    b=obs.full_profile(obs.from_dense([2,0]))
    c=obs.full_profile(obs.from_dense([12,10]))
    probe=(13,1)  # -3 * unphased + 1 * phased
    assert (a,b,c)==((2,6),(2,2),(6,2))
    assert all(v!=0 for v in a+b+c)
    assert zero_probe(a,probe,16)
    assert not zero_probe(b,probe,16)
    assert zero_probe(c,probe,16)
    assert null_certificate(a,16).generators==((13,1),(8,0))
    assert zero_signature_exhaustive(a,16)==zero_signature_exhaustive(c,16)
    assert zero_signature_exhaustive(a,16)!=zero_signature_exhaustive(b,16)
    out['dark_port_puzzle']={'modulus':16,'source_a_profile':a,'source_b_profile':b,
       'source_c_unit_equivalent_profile':c,'single_character_zero_tests':[False,False],
       'interference_probe':probe,'outcomes':[(sum(x*y for x,y in zip(probe,profile)))%16 for profile in (a,b,c)],
       'number_of_zero_generators':len(null_certificate(a,16).generators)}

    # Pullback instead of forward physical propagation, including noncommuting sums.
    rng=Random(2026120404)
    obs=CosetObserver(5,16,0b10101,(0b00101,0b11010))
    pull_checks=0
    for _ in range(500):
        u=[rng.randrange(16) for _ in range(1<<obs.r)]
        code=obs.from_marginal(u)
        p=obs.full_profile(code)
        terms=[(rng.randrange(-5,6), modes(obs.phase_basis)[rng.randrange(1<<obs.r)],rng.randrange(1<<obs.k)) for __ in range(3)]
        test=tuple(rng.randrange(16) for __ in range(1<<obs.r))
        after=obs.profile_step(p,terms)
        backward=probe_pullback(obs,test,terms)
        assert backward==probe_pullback_fast(obs,test,terms)
        assert sum(x*y for x,y in zip(test,after))%16==sum(x*y for x,y in zip(backward,p))%16
        u_scalar=rng.choice(units(obs.m))
        scaled=scale_code(obs,code,u_scalar)
        assert canonical_zero_code(obs,obs.step(scaled,terms))==canonical_zero_code(obs,obs.step(code,terms))
        assert zero_probe(after,test,16)==zero_probe(p,backward,16)
        pull_checks+=1
    out['zero_pullback_and_contextual_closure']={'random_signed_wave_operator_checks':pull_checks,'all_passed':True}

    # Reuse the independently checked 72-stage signed-switch instance.  All
    # *individual* queried frequencies are nonzero, and yet their difference
    # forms a dark port for one source but not the other.
    ob,rounds=puzzle()
    _,_,p0=puzzle_solve(ob,rounds,0)
    _,_,p1=puzzle_solve(ob,rounds,1)
    assert p0==(5,5,1,1,13,13,1,1)
    assert p1==(13,11,1,7,13,11,9,15)
    target_test=(15,1,0,0,0,0,0,0) # -Φ0 + Φ1
    zero0=zero_probe(p0,target_test,16)
    zero1=zero_probe(p1,target_test,16)
    assert zero0 and not zero1
    # Backward propagation solves all 2^20 candidate starting locations by
    # checking just 2^r sign projections, without enumerating physical states.
    source_classes=zero_source_classes(ob,target_test,rounds)
    assert source_classes['zero_coset_indices']==(0,6)
    assert source_classes['physical_dark_count']==262144
    for y in range(1<<ob.r):
        x=find_physical_representative(ob,y)
        _,_,profile=puzzle_solve(ob,rounds,x)
        exact=sum(a*b for a,b in zip(profile,target_test))%ob.m
        from wave_coset import sign
        predicted=sign(ob.q&x)*source_classes['per_coset_residues'][y]%ob.m
        assert exact==predicted
        assert (exact==0)==(y in source_classes['zero_coset_indices'])
    fibers=dark_affine_fibers(ob,target_test,rounds)
    assert fibers['affine_dimension']==17
    assert fibers['total_dark_locations']==262144
    assert len(fibers['particular_solutions'])==2
    assert len(fibers['common_kernel_basis'])==17
    for _,x in fibers['particular_solutions']:
        assert ob.project(x) in source_classes['zero_coset_indices']
        for _ in range(100):
            random_shift=0
            for z in fibers['common_kernel_basis']:
                if rng.randrange(2): random_shift^=z
            assert ob.project(x^random_shift) in source_classes['zero_coset_indices']
    out['backward_all_initial_locations'] = source_classes
    out['compressed_solution_affine_fibers'] = fibers
    out['long_wave_puzzle']={'k':20,'rounds':72,'nominal_paths':3**72,
       'physical_dimension':2**20,'phase_rank':3,'modulus':16,
       'value_profile_count':ob.cardinality,'zero_profile_count':zero_class_count(ob),
       'value_bits':int(ob.ideal_bits),'minimal_zero_bits':zero_class_bits(ob),
       'source0_profile':p0,'source1_profile':p1,'darkness_probe':target_test,
       'source0_probe_value':sum(a*b for a,b in zip(p0,target_test))%16,
       'source1_probe_value':sum(a*b for a,b in zip(p1,target_test))%16}

    # Small independent oracle: zero difference after actual signed operator steps.
    small=CosetObserver(4,16,0,(3,12))
    stages=[[(1,0,0),(2,3,1),(2,12,4)],[(1,0,0),(2,15,2),(2,3,8)],
            [(1,0,0),(2,12,3),(2,15,5)],[(1,0,0),(2,3,7),(2,12,9)],
            [(1,0,0),(2,15,6),(2,3,10)]]
    from wave_coset import physical_step
    for x in range(16):
        physical=[int(i==x) for i in range(16)]
        for stage in stages: physical=physical_step(physical,stage,16)
        profile=tuple(small.direct_character(physical,t) for t in range(4))
        _,_,q=puzzle_solve(small,stages,x)
        assert profile==q
        for coeff in itertools.product(range(4),repeat=4):
            assert zero_probe(profile,coeff,16)==zero_probe(q,coeff,16)
    small_test=(15,1,0,0)
    small_classes=zero_source_classes(small,small_test,stages)
    actual_dark=set()
    for x in range(16):
        physical=[int(i==x) for i in range(16)]
        for stage in stages: physical=physical_step(physical,stage,16)
        profile=tuple(small.direct_character(physical,t) for t in range(4))
        if zero_probe(profile,small_test,16): actual_dark.add(x)
    predicted_dark={x for x in range(16) if small.project(x) in small_classes['zero_coset_indices']}
    assert actual_dark==predicted_dark
    assert len(actual_dark)==small_classes['physical_dark_count']
    out['small_all_paths_wave']={'source_positions':16,'all_wave_outputs_and_zero_combinations_checked':16*4**4,
        'dark_start_positions':sorted(actual_dark), 'predicted_count':small_classes['physical_dark_count']}

    # Independent random complete-search boundary: classify *every* physical
    # starting impulse from the pulled-back observation without enumerating
    # those states in the algorithm, then compare against forward execution.
    random_searches=[]
    for k in (3,4,5,6):
        obs=CosetObserver(k,16,rng.randrange(1<<k),tuple(1<<i for i in range(min(3,k))))
        ps=modes(obs.phase_basis)
        for experiment in range(12):
            rounds=[[(1,0,0)]+[(rng.choice([-3,-2,-1,1,2,3]),
                  ps[rng.randrange(1<<obs.r)],rng.randrange(1<<k)) for __ in range(2)]
                  for _ in range(5)]
            test=tuple(rng.randrange(16) for _ in range(1<<obs.r))
            info=zero_source_classes(obs,test,rounds)
            predicted={x for x in range(1<<k) if obs.project(x) in info['zero_coset_indices']}
            actual=set()
            for x in range(1<<k):
                _,_,profile=puzzle_solve(obs,rounds,x)
                if zero_probe(profile,test,16): actual.add(x)
            assert actual==predicted
            assert len(actual)==info['physical_dark_count']
            random_searches.append((k,len(actual)))
    out['random_complete_start_search']={'cases':len(random_searches),
        'all_completions_replayed':sum(1<<k for k,_ in random_searches),
        'agreed_with_pullback':True}

    return out

if __name__=='__main__':
    data=run()
    path=os.path.join(os.path.dirname(__file__),'..','evidence','null_observer.json')
    os.makedirs(os.path.dirname(path),exist_ok=True)
    with open(path,'w') as f: json.dump(data,f,indent=2,sort_keys=True)
    print(json.dumps(data,indent=2,sort_keys=True))
