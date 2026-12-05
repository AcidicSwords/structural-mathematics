"""Independent small-domain closure checks and physical coordinate synthesis."""
from itertools import combinations_with_replacement,product
from random import Random
from pathlib import Path
from math import isqrt
import json
from support_bdd import acquire,ResourceLimit
from coordinate_optimizer import (value,results,partners,closure,allocate,replay,
                                  optimize,coordinate_pass,ancestors,schedule)


def brute(starts,targets,recipes):
    V=sorted(recipes);best=None
    for bits in range(1<<len(V)):
        allowed={v for i,v in enumerate(V) if bits>>i&1}
        live=set(starts)
        while True:
            nxt=live|{v for v in allowed if any(a in live and b in live for _,a,b in recipes[v])}
            if nxt==live:break
            live=nxt
        if set(targets)<=live and (best is None or len(allowed)<best):best=len(allowed)
    return best


def run():
    rng=Random(1205);checks=0
    for limit in range(1,13):
        for a,t in product(range(1,limit+1),repeat=2):
            got={b for b,_ in partners(t,a,limit)}
            expected={b for b in range(1,limit+1) if any(v==t for v,_ in results(a,b,limit))}
            assert got==expected
            checks+=1
    decisions=0
    for limit in range(3,10):
        for _ in range(40):
            S={rng.randrange(1,limit+1)};T={rng.randrange(1,limit+1) for _ in range(3)}
            R={v:set() for v in range(1,limit+1) if v not in S}
            for a,b in combinations_with_replacement(range(1,limit+1),2):
                for v,r in results(a,b,limit):
                    if v in R and v not in r[1:] and rng.randrange(3):R[v].add(r)
            answer,_,_,_,_=acquire(S,T,R,prefer=set(R),node_cap=30000)
            assert (None if answer is None else len(answer))==brute(S,T,R)
            if answer is not None:
                reached,_=closure(S,R,answer,{})
                assert T<=reached
            decisions+=1
    R={3:{('-',5,2)},5:{('+',3,2)}}
    assert acquire({2},{3,5},R)[0] is None
    R[1]={('/',2,2)};R[3].add(('+',2,1))
    assert acquire({2},{3,5},R)[0]=={1,3,5}
    try:acquire({2},{3,5},R,node_cap=2)
    except ResourceLimit:pass
    # All selected values can be mandatory, so a cap need not actually bind.
    print('PASS:',checks,'inverse-operation comparisons;',decisions,'independent finite grammar optima')

    # No shared helper is supplied. The starts contain private factorizations
    # of each target and the factors of a latent two-write common multiplier.
    p=100;primes=[]
    while len(primes)<24:
        p+=18
        while any(p%d==0 for d in range(2,isqrt(p)+1)):p+=1
        primes.append(p)
    a,b,c=primes[:3];h=a*b*c
    starts=[a,b,c];targets=[];g={}
    for i in range(8):
        r,s,t=primes[3+i*2],primes[4+i*2],primes[20+i%4]
        A,B,C,d=a*r,b*s,c*t,r*s*t
        starts.extend((A,B,C,d));v=A*B;z=v*C;g[v]=('*',A,B);g[z]=('*',v,C);targets.append(z)
    starts=list(dict.fromkeys(starts));limit=10**18
    assert h not in set(starts)|set(g)
    assert all(v!=h for x,y in combinations_with_replacement(starts,2) for v,_ in results(x,y,limit))
    old=allocate(g,starts,targets,limit,48,list(g));assert len(old)==16
    new,stats=optimize(starts,targets,limit,48,old,group_cap=512,passes=3)
    assert len(new)==10 and stats['saved']==6
    graph=replay(starts,targets,limit,48,new)
    assert h in graph
    print('PASS: acquired shared multiplier from source; 16 -> 10 actual legal instructions,',len(starts),'starts')

    # Bind the large-puzzle arithmetic to the retained exact integer fixture.
    # It is not a replay of the complete Kaggle CSV or a leaderboard claim.
    path=Path(__file__).with_name('dictionary_width.json')
    if path.exists():
        d=json.loads(path.read_text());D=d['dictionary_in_first_write_order'];S=D[:4]
        T=sorted(set(d['missing_target_after_deleting_each_value']));L=d['value_limit']
        assert len(D)==243 and len(T)==30 and set(T)<=set(D)
        G={};live=set(S)
        for v in D[4:]:
            M,_=ancestors(S,G)
            rr=[r for a in sorted(live) for b,r in partners(v,a,L) if b in live]
            G[v]=min(rr,key=lambda r:((M[r[1]]|M[r[2]]).bit_count(),r));live.add(v)
            assert value(*G[v],L)==v
        cand,stats=coordinate_pass(S,T,L,G,512,400000)
        for v,r in cand[0].items():assert value(*r,L)==v
        assert len(cand[0])<=len(G)
        print('Retained large-row coordinate scan:',stats,'best numerical writes',len(cand[0]))

if __name__=='__main__':run()
