"""Demand-side one-value exchange, including cost-neutral storage repairs.

The original dictionary is the source, not a global optimality assumption.
On a completed deletion slice, a new helper must be both a first-entry
value and an inverse return partner into the retained dictionary. A
successful numerical trace must still undergo physical allocation/replay.
"""
from collections import defaultdict,Counter
from itertools import combinations_with_replacement
from math import isqrt
from time import monotonic
from implicit_boundary import outcomes
from receiver_cuts import partners


def bank(V,L):
    V=set(V);p=defaultdict(list)
    for a,b in combinations_with_replacement(sorted(V),2):
        for t,r in outcomes(a,b,L):
            if t in V and t not in (a,b):p[t].append(r)
    return p


def close(B,V,p,rank):
    live=set(B);g={};todo=set(V)-live
    # prefer original source write order among feasible outputs
    while todo:
        n=len(todo)
        for v in sorted(todo,key=lambda v:(rank.get(v,len(rank)),v)):
            opts=[r for r in p.get(v,()) if r[1] in live and r[2] in live]
            if opts:
                g[v]=min(opts,key=lambda r:(max(rank.get(x,-1) for x in r[1:]),r));live.add(v);todo.remove(v)
        if len(todo)==n:break
    return live,g


def entry_recipe(v,R,L):
    for a in R:
        for b in partners(v,a,L):
            if b in R:
                for t,r in outcomes(a,b,L):
                    if t==v:return r
    return None


def prune(g,T):
    need=set(T)
    for v,r in reversed(list(g.items())):
        if v in need:need.update(r[1:])
    return {v:r for v,r in g.items() if v in need}


def exchanges(B,T,D,L,seconds=15,report=None):
    B=set(B);T=set(T)-B;D=tuple(dict.fromkeys(D));
    if not B or not B|T<=set(D) or any(type(v) is not int or not 1<=v<=L for v in D):raise ValueError('bad exchange carrier')
    rank={v:i for i,v in enumerate(D)};V=set(D);p=bank(V,L)
    deadline=monotonic()+seconds;stat=dict(omissions=0,return_values=0,entries=0,replayed=0,witnesses=0)
    for h in D:
        if monotonic()>deadline:break
        if h in B|T:continue
        R,g=close(B,V-{h},p,rank);E=V-R-{h}
        stat['omissions']+=1
        if T<=R:
            yield h,None,prune(g,T),stat.copy();continue
        # The first return to the old dictionary must use the single
        # novel value. Acquire all such candidates from blocked receivers.
        candidates=set()
        for t in E:
            for a in R:candidates.update(partners(t,a,L))
            if t%2==0:candidates.add(t//2)
            a=isqrt(t)
            if a*a==t:candidates.add(a)
        candidates-=V;stat['return_values']+=len(candidates)
        if not candidates:continue
        # Acquire exact entry by a hash intersection when cheaper than
        # inverse scanning the candidate output against all live values.
        direct={}
        if len(candidates)>=len(R)//2:
            for a,b in combinations_with_replacement(sorted(R),2):
                for v,r in outcomes(a,b,L):
                    if v in candidates:direct.setdefault(v,r)
        else:
            for v in sorted(candidates):
                r=entry_recipe(v,R,L)
                if r is not None:direct[v]=r
        stat['entries']+=len(direct)
        for v,r in sorted(direct.items()):
            if monotonic()>deadline:break
            # All old-old recipes are retained. Acquire only new incidences
            # into the actual omitted region, not the ambient arithmetic.
            pp={t:list(p.get(t,())) for t in E}
            for a in V-{h}|{v}:
                for t,rr in outcomes(a,v,L):
                    if t in E and t not in (a,v):pp[t].append(rr)
            rr,gg=close(R|{v},V-{h}|{v},pp,rank);stat['replayed']+=1
            if T<=rr:
                ans=prune({**g,v:r,**gg},T);stat['witnesses']+=1
                yield h,v,ans,stat.copy()
    if report is not None:report.update(stat,complete=stat['omissions']==len(V-B-T) and monotonic()<=deadline)

