"""Independent truth-table oracles and rank/quantifier boundary examples."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from itertools import product as cube
from random import Random
from existential_frontier import (Train,Basis,action,constant,clause,minimize,product,xor,restrict,exists_one,possibilities,solve)
rng=Random(64126)
def truth(n,C,w):return int(all(any(w[abs(x)-1]==int(x>0) for x in c) for c in C))
def rank_rows(rows):
    B={}
    for x in rows:
        while x:
            p=x.bit_length()-1
            if p not in B:B[p]=x;break
            x^=B[p]
    return len(B)
def ranks(F):
    n=F.n
    return tuple(rank_rows(sum(F.eval(a+b)<<j for j,b in enumerate(cube((0,1),repeat=n-i))) for a in cube((0,1),repeat=i)) for i in range(n+1))
checks=0;projections=0;patterns=0;rankchecks=0;decisions=0
for trial in range(100):
    n=rng.randrange(0,7);C=[tuple(rng.choice((-1,1))*rng.randrange(1,n+1) for _ in range(rng.randrange(0,4))) if n else () for _ in range(rng.randrange(0,7))]
    F=constant(n,1);partial=[];states=list(cube((0,1),repeat=n))
    for c in C:
        partial.append(c);F=minimize(product(F,clause(n,c)))
        assert all(F.eval(w)==truth(n,partial,w) for w in states);checks+=len(states)
        r=ranks(F);assert (not any(r) and F.start==0) or F.widths==r;rankchecks+=len(r)
    for _ in range(3):
        pat=tuple(rng.choice((None,0,1)) for _ in range(n));allowed=[w for w in states if all(a is None or a==b for a,b in zip(pat,w))]
        got=possibilities(F,pat);assert set(got)=={truth(n,C,w) for w in allowed}
        assert all(w in allowed and truth(n,C,w)==b for b,w in got.items());patterns+=1
    if n:
        i=rng.randrange(n);G=exists_one(F,i)
        assert all(G.eval(w)==max(F.eval(w[:i]+(b,)+w[i+1:]) for b in (0,1)) for w in states);projections+=len(states)
    for forget in (False,True):
        out=solve(n,C,forget=forget)
        yes=any(truth(n,C,w) for w in states)
        assert out['status']==('SAT' if yes else 'UNSAT')
        if yes:assert truth(n,C,out['witness'])
        decisions+=1
print('small',dict(systems=100,truth_checks=checks,projection_checks=projections,patterns=patterns,rank_checks=rankchecks,decisions=decisions),flush=True)
# Fixed blocked variable order, equality on each pair: full truth cut rank 2^k,
# but after the two clauses of a pair its private variables can be forgotten.
for k in (4,8,16,24):
    C=[c for i in range(1,k+1) for c in ((-i,k+i),(i,-k-i))]
    out=solve(2*k,C,forget=True,cap=8);assert out['status']=='SAT' and out['peak']<=4
    print('equality',k,'full_cut_rank',2**k,'live_peak',out['peak'],flush=True)
# Cap refusal must not become NO.
C=[c for i in range(1,5) for c in ((-i,4+i),(i,-4-i))]
assert solve(8,C,forget=False,cap=4)['status']=='UNRESOLVED'
# Projection of u^T M v: explicit ordered program of width 2r+2.
def bilinear(r):
    w=2*r+2;out=w-1;n=r+r*r+r
    U=[]
    for i in range(r):U.append((0,1+i))
    for i in range(r):
        for j in range(r):U.append((1+i,1+r+j))
    for j in range(r):U.append((1+r+j,out))
    C=[]
    for i,(a,b) in enumerate(U):
        core=[]
        for bit in (0,1):
            rows=tuple((1<<j)^((1<<b) if bit and j==a else 0) for j in range(w))
            if i==0:rows=(rows[0],)
            if i==n-1:rows=tuple((x>>out)&1 for x in rows)
            core.append(rows)
        C.append(tuple(core))
    return Train((1,)+(w,)*(n-1)+(1,),tuple(C))
for r in (1,2,3):
    F=bilinear(r);masks=list(cube((0,1),repeat=r));profiles=set();checks=0
    for M in cube((0,1),repeat=r*r):
        profile=0
        for j,v in enumerate(masks):
            expected=int(any(sum(M[a*r+b]*v[b] for b in range(r))%2 for a in range(r)))
            got=possibilities(F,(None,)*r+M+v);assert (1 in got)==bool(expected)
            for b,w in got.items():
                u=w[:r];actual=sum(u[a]*M[a*r+c]*v[c] for a in range(r) for c in range(r))%2
                assert F.eval(w)==actual==b
            profile|=expected<<j;checks+=1
        profiles.add(profile)
    assert rank_rows(profiles)==2**r-1
    assert len(profiles)==(2,5,16)[r-1]
    print('projection',r,'source_width',F.width,'profiles',len(profiles),'projected_rank',rank_rows(profiles),'comparisons',checks,flush=True)
# Same-count cancellation is not a zero existential observation.
assert possibilities(constant(5,1),(None,)*5)=={1:(0,)*5}
print('passed',flush=True)
# Compare the small Schur-product row chart with explicitly expanded tensors.
from existential_frontier import tensor_row_chart,synchronized,verify_synchronized
from math import prod
checks=0
for _ in range(180):
    widths=tuple(rng.randrange(1,5) for _ in range(rng.randrange(1,5)))
    vs=[tuple(rng.randrange(1<<w) for w in widths) for _ in range(rng.randrange(1,8))]
    full=[sum(int(all((v[a]>>t)&1 for a,t in enumerate(c)))<<j for j,v in enumerate(vs)) for c in cube(*[range(w) for w in widths])]
    a=tensor_row_chart(vs,widths)
    assert rank_rows(full)==rank_rows(a)==rank_rows(full+a)==len(a)
    checks+=1
print('factored tensor row charts',checks,flush=True)
checks=0
for _ in range(80):
    n=rng.randrange(1,7);C=[tuple(rng.choice((-1,1))*rng.randrange(1,n+1) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(1,7))]
    fs=[minimize(clause(n,c)) for c in C]
    pat=tuple(rng.choice((0,1,None)) for _ in range(n))
    yes=any(truth(n,C,w) and all(a is None or a==b for a,b in zip(pat,w)) for w in cube((0,1),repeat=n))
    out=synchronized(fs,pat,certificate=True)
    assert verify_synchronized(fs,pat,out['prefixes'])==out['status']
    assert out['status']==('SAT' if yes else 'UNSAT')
    if yes:assert truth(n,C,out['witness']) and all(a is None or a==b for a,b in zip(pat,out['witness']))
    checks+=1
print('synchronized decisions',checks,flush=True)
# 64 repeated width-two observers; product width 2^64 but actual same-word
# span has only two directions. This is NOT independent occurrence selection.
f=clause(8,(1,8));out=synchronized([f]*64,cap=4)
assert out['status']=='SAT' and out['peak']==2 and out['product_peak']==2**64
print('shared source',out,flush=True)
# Distinct constraints, shared controlling bit. Individual clause trains are
# minimized first. A bad source order exposes exponentially many prefixes.
n=65;fs=[minimize(clause(n,(1,j))) for j in range(2,n+1)]
out=synchronized(fs,cap=4)
assert out['status']=='SAT' and out['peak']==2 and out['product_peak']==2**64
print('64 distinct clauses',out,flush=True)
fs=[minimize(clause(9,(j,9))) for j in range(1,9)]
out=synchronized(fs,cap=16)
assert out['status']=='UNRESOLVED' and out['peak']==17
print('unfavourable source order',out,flush=True)

# Same-occurrence correlation and malformed UNSAT certificate rejection.
fs=[clause(1,(1,)),clause(1,(-1,))]
out=synchronized(fs,certificate=True)
assert out['status']=='UNSAT' and verify_synchronized(fs,(None,),out['prefixes'])=='UNSAT'
f=clause(2,(2,));out=synchronized([f],certificate=True)
assert out['status']=='SAT'
for bad in (((),(),()),(out['prefixes'][0],out['prefixes'][1],()),
            (out['prefixes'][0],((2,),),out['prefixes'][2])):
    try:verify_synchronized([f],(None,None),bad);raise AssertionError('bad proof accepted')
    except ValueError:pass
print('certificate replay',{'random_cases':80,'fixed_shared_choice_breaker':1,'malformed_rejected':3},flush=True)
# Odd-charge Tseitin: exact prefix ranks via graph incidence, independent
# boundary syndrome enumeration, and transfer from parity to CNF factors.
from existential_frontier import parity
rankchecks=0;syndrome_checks=0;cnf_checks=0
for nv,E in [(4,[(a,b) for a in range(4) for b in range(a+1,4)]),
             (6,[(a,b) for a in range(3) for b in range(3,6)]),
             (6,[(a,(a+1)%6) for a in range(6)])]:
    for trial in range(8):
        E=E[:];rng.shuffle(E);n=len(E);charge=[1]+[0]*(nv-1)
        incident=[[i for i,(a,b) in enumerate(E) if v in (a,b)] for v in range(nv)]
        fs=[parity(n,ls,q) for ls,q in zip(incident,charge)]
        out=synchronized(fs,certificate=True);assert out['status']=='UNSAT'
        assert verify_synchronized(fs,(None,)*n,out['prefixes'])=='UNSAT'
        for i in range(n):
            seen={v for v,ls in enumerate(incident) if any(j<i for j in ls)}
            B={v for v in seen if any(j>=i for j in incident[v])};C=seen-B
            parts=[{v} for v in range(nv)]
            for a,b in E[:i]:
                P=parts[a]|parts[b]
                for v in P:parts[v]=P
            c=len({frozenset(parts[v]) for v in seen})
            expected=2**(len(B)-c)
            assert len(out['prefixes'][i])==expected;rankchecks+=1
            sigs=set()
            for w in cube((0,1),repeat=i):
                syndrome=[sum(w[j] for j in ls if j<i)%2 for ls in incident]
                if all(syndrome[v]==charge[v] for v in C):sigs.add(tuple(syndrome[v] for v in sorted(B)))
            assert len(sigs)==expected;syndrome_checks+=1
        if nv==4 and trial<4:
            clauses=[]
            for ls,q in zip(incident,charge):
                for w in cube((0,1),repeat=len(ls)):
                    if sum(w)%2!=q:clauses.append(tuple(-j-1 if b else j+1 for j,b in zip(ls,w)))
            cnf=synchronized([minimize(clause(n,c)) for c in clauses],certificate=True)
            assert cnf['status']=='UNSAT'
            assert all(len(a)>=len(b) for a,b in zip(cnf['prefixes'],out['prefixes']));cnf_checks+=n+1
print('Tseitin',{'edge_orders':24,'prefix_rank_checks':rankchecks,'independent_syndrome_checks':syndrome_checks,'CNF_rank_transfer_checks':cnf_checks},flush=True)
# Translation to affine consequences and the remaining nonlinear port.
from existential_frontier import affine_residual,project
for trial in range(100):
    n=rng.randrange(0,9);tables=[]
    for _ in range(rng.randrange(0,8)):
        ids=tuple(rng.sample(range(n),rng.randrange(0,min(n,4)+1)))
        S={s for s in range(1<<len(ids)) if rng.randrange(3)}
        tables.append((ids,S))
    out=affine_residual(n,tables)
    yes=any(all(project(x,ids) in S for ids,S in tables) for x in range(1<<n))
    assert out['status']==('SAT' if yes else 'UNSAT')
    if yes:
        x=sum(b<<i for i,b in enumerate(out['witness']));assert all(project(x,ids) in S for ids,S in tables)
print('affine residual random',100,flush=True)
# K_3,3 odd parity contradiction, exact local affine recognition (not a named
# parity assumption in the solver). All local relations are supplied as tables.
E=[(a,b) for a in range(3) for b in range(3,6)]
T=[]
for v in range(6):
    ids=tuple(i for i,e in enumerate(E) if v in e);q=int(v==0)
    T.append((ids,{x for x in range(1<<len(ids)) if x.bit_count()%2==q}))
out=affine_residual(len(E),T,cap=0);assert out['status']=='UNSAT' and out['rounds']==1
print('Tseitin affine bypass',out,flush=True)
# 100 variables, 96 exact affine copy conditions, and a nonlinear residual
# on four joint directions; no enumeration of the 100-dimensional source.
T=[((j%4,j),{0,3}) for j in range(4,100)]
T.extend([((4,5,6),set(range(1,8))),((96,97,99),set(range(7)))])
out=affine_residual(100,T,cap=4)
assert out['status']=='SAT' and out['affine_rank']==96 and out['residual_rank']==4
print('affine plus nonlinear', {k:v for k,v in out.items() if k!='witness'},flush=True)
assert affine_residual(100,T,cap=3)['status']=='UNRESOLVED'
