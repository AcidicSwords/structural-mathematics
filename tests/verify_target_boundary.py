"""Exact small-domain verification of JP.10-14, independent source oracles."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from itertools import product, combinations
from collections import Counter, defaultdict
from random import Random
from target_boundary import (unit_orbit,zero_signatures,activation_coefficient,orientation_cover,
    read_twice_sat,opposite_edge_cnf,cut_profile,split_occurrences,conflict_graph)
rng=Random(1014)
# All pure zero tests, all coefficient tensors in the indicated small rings.
forms=classes=0
for m,dims in [(2,(2,2,2)),(3,(2,2)),(4,(2,2)),(8,(2,2)),(4,(2,2,2)),(6,(2,2))]:
    S=zero_signatures(m,dims);a={};b={}
    for f,s in S.items():
        u=unit_orbit(f,m)
        assert a.setdefault(s,u)==u and b.setdefault(u,s)==s
    print('pure zeros',m,dims,len(S),len(a),flush=True);forms+=len(S);classes+=len(a)
print('rigidity totals',forms,classes,flush=True)
# Graph cases: activation coefficients, opposite-literal CNF and orientation.
graphs=coefficients=cuts=normchecks=rectchecks=0
for trial in range(72):
    n=rng.randrange(1,7);allE=list(combinations(range(n),2));rng.shuffle(allE);E=allE[:rng.randrange(min(7,len(allE))+1)];m=len(E)
    C=opposite_edge_cnf(n,E)
    states=list(product((0,1),repeat=m))
    def violated(c,w):return not any(w[abs(a)-1]==int(a>0) for a in c)
    energies=[tuple(violated(c,w) for c in C) for w in states]
    for S in product((0,1),repeat=n):
        I=[j for j,b in enumerate(S) if b];pred=0 if any(S[u] and S[v] for u,v in E) else 1<<(m-sum(int(S[u])+int(S[v]) for u,v in E))
        assert activation_coefficient(m,C,I)==sum(all(e[j] for j in I) for e in energies)==pred;coefficients+=1
    yes=any(not any(e) for e in energies);R=orientation_cover(n,E);assert (R['status']=='SAT')==yes
    Q=read_twice_sat(m,C);assert (Q['status']=='SAT')==yes
    if yes:assert not any(violated(c,Q['witness']) for c in C)
    else:assert len(R['edges'])==len(R['component'])-1
    graphs+=1
    # Actual consistency matrix represented sparsely by row support; all cuts.
    incident=[[i for i,(a,b) in enumerate(E) if v in (a,b)] for v in range(n)]
    for S in product((0,1),repeat=n):
        left=[i for i in range(n) if S[i]];right=[i for i in range(n) if not S[i]]
        def label(w,V):return tuple(sum(w[j]<<k for k,j in enumerate(incident[v])) for v in V)
        table=defaultdict(set)
        for w in states:table[label(w,left)].add(label(w,right))
        R=cut_profile(n,E,left);parts=set(map(frozenset,table.values()))
        assert len(parts)==R['rank'] and all(not (a&b) for a,b in combinations(parts,2))
        assert sum(map(len,table.values()))==R['norm_squared']
        for b in parts:
            rows=[a for a in table if table[a]==b];assert len(rows)*len(b)==R['rectangle_cap'];rectchecks+=1
        cuts+=1
        # Exact squared Frobenius inequality, rank at most r, signed factors.
        if rng.randrange(9):continue
        r=rng.randrange(1,4);L=list(table);U=sorted(set().union(*table.values()))
        A=[{a:rng.randrange(-3,4) for a in L} for _ in range(r)]
        B=[{b:rng.randrange(-3,4) for b in U} for _ in range(r)]
        inner=sum(sum(A[j][a]*B[j][b] for j in range(r)) for a in L for b in table[a])
        norm=sum(sum(A[j][a]*B[j][b] for j in range(r))**2 for a in L for b in U)
        assert inner**2*R['rank']<=r*R['norm_squared']*norm;normchecks+=1
print('graph',dict(graphs=graphs,activation_coefficients=coefficients,cuts=cuts,rectangles=rectchecks,signed_norm_checks=normchecks),flush=True)
# General read-twice clauses, including pure variables, empty clauses and tautologies.
for trial in range(250):
    n=rng.randrange(0,8);C=[[] for _ in range(rng.randrange(1,8))]
    for i in range(n):
        for _ in range(rng.randrange(3)):rng.choice(C).append(rng.choice((-1,1))*(i+1))
    R=read_twice_sat(n,C)
    def ok(x):return all(any(x[abs(a)-1]==int(a>0) for a in c) for c in C)
    yes=any(map(ok,product((0,1),repeat=n)));assert R['status']==('SAT' if yes else 'UNSAT')
    if yes:assert ok(R['witness'])
print('general read twice',250,flush=True)
# Independent-set projection: choose one local pattern per group, enforce graph
# adjacency, and compare weighted top-degree coefficient to original CSP.
checks=0;maxdegree=0
for trial in range(60):
    n=rng.randrange(1,5);T=[]
    for _ in range(rng.randrange(1,5)):
        ids=tuple(rng.sample(range(n),rng.randrange(1,min(n,3)+1)))
        T.append((ids,{a for a in range(1<<len(ids)) if rng.randrange(3)}))
    # Unary input-weight factors make every original bit a named monomial weight.
    start=len(T);T.extend([((i,),{0,1}) for i in range(n)])
    origin,U=split_occurrences(n,T);L,E,G=conflict_graph(U);adj=[set() for _ in L]
    for a,b in E:adj[a].add(b);adj[b].add(a)
    maxdegree=max([maxdegree]+list(map(len,adj)));assert maxdegree<=55
    assert all(sum(i in ids for ids,_ in U)<=3 for i in range(len(origin)))
    got=Counter()
    def walk(j,chosen,mask):
        if j==len(G):got[mask]+=1;return
        for v in G[j]:
            if not adj[v]&chosen:
                k,s=L[v];assert k==j
                walk(j+1,chosen|{v},mask|(s<<(k-start)) if start<=k<start+n else mask)
    walk(0,set(),0)
    expected=Counter()
    for w in product((0,1),repeat=n):
        if all(sum(w[v]<<i for i,v in enumerate(ids)) in S for ids,S in T):expected[sum(a<<i for i,a in enumerate(w))]+=1
    assert got==expected;checks+=1
print('weighted independent-set projection',checks,'max_degree_seen',maxdegree,flush=True)
print('all assertions passed',flush=True)
