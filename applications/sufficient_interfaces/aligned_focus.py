"""Aligned scalar probes detect every structural joint obstruction, over Z/N.

The acquisition takes no prime factors, only the certified source, mu, and
filter polynomials. For a physical scalar stream, substitute H^{-1}e_t for
`mixture` after the same source and filter contract has been established.
"""
from pathlib import Path
import json,random
from math import gcd
from residual_ideals import trim,divrem_unit,add,scale,bezout_gcd_or_factor,replay_gcd_receipt,ModularSource


def aligned_acquire(source,mu,filters):
    N=source.N
    mu=trim(mu,N)
    cert=source.certify(mu)
    if not cert.get('free_observable_certificate') or not filters:
        raise ValueError('Need certified unit source and one or more probes')
    cs=[divrem_unit(a,mu,N)[1] for a in filters]
    r,m=len(mu)-1,len(cs)
    T=r*(m-1)
    for j in range(2,min(T+1,N)):
        d=gcd(j,N)
        if 1<d<N:
            return {'kind':'factor','factor':d,'method':'small divisor','integer':j}
    if N<=T:
        return {'kind':'prime','method':'complete trial division'}
    samples=[]
    for t in range(T+1):
        mixture=()
        for c in reversed(cs):
            mixture=add(scale(mixture,t,N),c,N)
        result=bezout_gcd_or_factor(mu,mixture,N)
        replay_gcd_receipt(N,result)
        if result['kind']=='factor':
            return {'kind':'factor','factor':result['factor'],'method':'scalar pivot',
                    't':t,'receipt':result}
        samples.append((t,tuple(result['gcd'])))
    minimum=min(len(g) for _,g in samples)
    best=[(t,g) for t,g in samples if len(g)==minimum]
    assert minimum==1 or len(best)>=m
    t0,g0=best[0]
    for t,g in best[1:]:
        for a,b in zip(g0,g):
            d=gcd(a-b,N)
            if a!=b:
                assert 1<d<N
                return {'kind':'factor','factor':d,'method':'aligned coefficient',
                        'samples':samples,'pair':[[t0,g0],[t,g]],'difference':a-b}
    assert all(not divrem_unit(c,g0,N)[1] for c in [mu]+cs)
    return {'kind':'regular','generator':list(g0),'common_annihilator':list(divrem_unit(mu,g0,N)[0]),
            'samples':samples,'interpolation_nodes':[t for t,g in best[:m]]}


def main():
    from check_integer_interfaces import independent_principal_check
    src=ModularSource.from_data(25,[[0,1],[0,0]],[1,0],[0,1])
    pair=aligned_acquire(src,(0,0,1),[(0,1),(5,1)])
    assert pair['factor']==5 and pair['method']=='aligned coefficient'
    rng=random.Random(1913)
    counts={'fixtures':0,'regular_generator':0,'factors':0,'nonregular_forced':0}
    for N in (9,15,25,35,49):
        for i in range(60):
            a,b=rng.randrange(N),rng.randrange(N)
            mu=(a,b,1)
            src=ModularSource.from_data(N,[[0,1],[-a,-b]],[1,0],[0,1])
            filters=[(rng.randrange(N),rng.randrange(N)) for _ in range(2)]
            result=aligned_acquire(src,mu,filters)
            principal=independent_principal_check(N,mu,filters)
            counts['fixtures']+=1
            if result['kind']=='regular':
                counts['regular_generator']+=1
                assert tuple(result['common_annihilator'])==principal
            else:
                counts['factors']+=1
                d=result['factor'];assert 1<d<N and N%d==0
            if principal is None:
                counts['nonregular_forced']+=1
                assert result['kind']=='factor'
    receipt={'torsion_fixture':pair,'small_cyclic_sources':counts}
    print(receipt)
    (Path(__file__).resolve().parent/'evidence/aligned_checks.json').write_text(json.dumps(receipt,indent=2)+'\n')

if __name__=='__main__':main()
