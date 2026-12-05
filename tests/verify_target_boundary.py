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
# Every exterior assignment: independently enumerate all private orientations.
from target_boundary import project_edge_interior,lift_edge_interior
cases=0;lifts=0
for trial in range(80):
    n=rng.randrange(1,7);k=rng.randrange(0,5);allE=list(combinations(range(n),2));rng.shuffle(allE);E=allE[:rng.randrange(min(len(allE),7)+1)]
    B=[tuple(rng.choice((-1,1))*rng.randrange(1,k+1) for _ in range(rng.randrange(4))) if k else () for _ in range(n)]
    C,_=project_edge_interior(n,E,B)
    for x in product((0,1),repeat=k):
        def hit(c):return any(x[abs(a)-1]==int(a>0) for a in c)
        covered={v for v,c in enumerate(B) if hit(c)}
        yes=any(covered|{E[i][b] for i,b in enumerate(w)}==set(range(n)) for w in product((0,1),repeat=len(E)))
        assert yes==all(map(hit,C));cases+=1
        if yes:
            h=lift_edge_interior(n,E,B,x);assert covered|set(h)==set(range(n));lifts+=1
        else:
            try:lift_edge_interior(n,E,B,x);raise AssertionError('invalid lift accepted')
            except ValueError:pass
print('boundary projection',dict(graphs=80,exterior_cases=cases,witness_lifts=lifts),flush=True)
# Large tree and cyclic components: no private enumeration or weighted count.
n=20000;E=[(i,i+1) for i in range(n-1)];B=[()]*n;B[17]=(1,);B[n-1]=(-2,)
C,_=project_edge_interior(n,E,B);assert C==[(-2,1)]
h=lift_edge_interior(n,E,B,(1,1));assert len(h)==n-1
E.append((n-1,0));C,_=project_edge_interior(n,E,B);assert C==[]
print('large projection',n,'vertices, one tree clause / no cycle clauses',flush=True)
# Exact automatic projection on arbitrary mixed-occurrence CNFs, not only
# supplied graph instances. Compare all residual exterior fibers.
from target_boundary import condense_cnf,lift_condensed
checks=lifts=rounds=0
for trial in range(240):
    n=rng.randrange(1,8);C=[tuple(rng.choice((-1,1))*rng.randrange(1,n+1) for _ in range(rng.randrange(1,5))) for _ in range(rng.randrange(0,9))]
    R=condense_cnf(n,C);left=[i for i in range(n) if i+1 not in R['removed']]
    def ok(w,F):return all(any(w[abs(a)-1]==int(a>0) for a in c) for c in F)
    possible={tuple(w[i] for i in left) for w in product((0,1),repeat=n) if ok(w,C)}
    for z in product((0,1),repeat=len(left)):
        w=[0]*n
        for i,b in zip(left,z):w[i]=b
        yes=ok(w,R['clauses']);assert yes==(z in possible);checks+=1
        if yes:
            out=lift_condensed(n,R,w);assert ok(out,C) and tuple(out[i] for i in left)==z;lifts+=1
    rounds=max(rounds,len(R['trace']))
    assert sum(map(len,R['clauses']))<=sum(map(len,C))
print('automatic CNF reduction',dict(systems=240,exterior_fibers=checks,witness_lifts=lifts,max_rounds=rounds),flush=True)
# Polarity basis (all ordinary clauses of one scope), across characteristics.
checks=0
for p in (2,3,5,7,11):
    for k in range(1,5):
        d=1<<k;A=[[int(i!=j)%p for i in range(d)] for j in range(d)];rank=0
        for j in range(d):
            r=next((i for i in range(rank,d) if A[i][j]),None)
            if r is None:continue
            A[r],A[rank]=A[rank],A[r];u=pow(A[rank][j],-1,p);A[rank]=[a*u%p for a in A[rank]]
            for i in range(rank+1,d):
                u=A[i][j];A[i]=[(a-u*b)%p for a,b in zip(A[i],A[rank])]
            rank+=1
        assert rank==d-int((d-1)%p==0);checks+=1
print('polarity span checks',checks,flush=True)
