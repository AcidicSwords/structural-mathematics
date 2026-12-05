"""Independent finite enumeration and oracle checks for CR.11–14."""
from itertools import product, combinations_with_replacement
from random import Random
from pathlib import Path
import sys,time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from condition_boundary import (Module, normalized, scale, unit, dot, matvec, boundary,
    prior_chart, plan, breaker, acquire, Transcript, Probe, replay)

def span(vs,d,m):
    S={(0,)*d}
    for v in vs:
        if v not in S:
            S={tuple((x[i]+a*v[i])%m for i in range(d)) for x in S for a in range(m)}
    return frozenset(S)

def closure(S,Ts,d,m):
    while True:
        N=span([*S,*(matvec(T,v,m) for T in Ts for v in S)],d,m)
        if N==S:return S
        S=N

def elements(M):return span(M.generators,M.n,M.m)
def preserves(T,S,m):return all(matvec(T,x,m) in S for x in S)
def submodules(d,m):
    V=list(product(range(m),repeat=d))
    return {span(xs,d,m):xs for xs in combinations_with_replacement(V,d)}

rng=Random(3114);start=time.monotonic();classification=0;implications=0;operators=0;hull_checks=0;probe_checks=0
for p,e,d in [(2,2,2),(2,3,2),(3,1,2),(2,1,3)]:
    m=p**e;V=list(product(range(m),repeat=d));Ss=list(submodules(d,m).items())
    Ts=[tuple(t[i*d:(i+1)*d] for i in range(d)) for t in product(range(m),repeat=d*d)]
    M=[Module(d,m,x) for _,x in Ss]; S=[s for s,_ in Ss]
    norm=[elements(normalized(x,p,e)[0]) for x in M]
    allowed=[frozenset(i for i,T in enumerate(Ts) if all(matvec(T,x,m) in s for x in g)) for s,g in Ss]
    assert all(norm[i]<=S[i] for i in range(len(S)))
    for i,j in product(range(len(S)),repeat=2):
        assert (allowed[i]==allowed[j])==(norm[i]==norm[j]);classification+=1
    vals=list(product(range(e+1),repeat=d))
    for a in vals:
        U=span([scale(p**a[i],unit(d,i),m) for i in range(d)],d,m);idx=S.index(U)
        for b in vals:
            G=[scale(p**b[i],unit(d,i),m) for i in range(d)]
            W=span(G,d,m);jdx=S.index(W)
            pred=all(max(0,b[i]-b[j])<=max(0,a[i]-a[j]) for i in range(d) for j in range(d))
            assert pred==(allowed[idx]<=allowed[jdx]);implications+=1
            h=[min(e,min(b[j]+max(0,a[i]-a[j]) for j in range(d))) for i in range(d)]
            H=span([scale(p**h[i],unit(d,i),m) for i in range(d)],d,m)
            direct=span([matvec(Ts[k],x,m) for k in allowed[idx] for x in G],d,m)
            assert H==direct;hull_checks+=1
    operators+=len(Ts)
    print('classification fixture',{'p':p,'e':e,'d':d,'modules':len(S),'operators':len(Ts)},flush=True)
    for rep in range(40):
        i,j,k=(rng.randrange(len(S)) for _ in range(3))
        H=[rng.choice(V)] if rep%2 else []
        C=prior_chart(d,m,[M[i],M[j]],H)
        possible=[z for z in allowed[i]&allowed[j] if all(not any(matvec(Ts[z],x,m)) for x in H)]
        P=plan(M[k],C,p); B=breaker(M[k],C)
        assert (B is None)==all(z in allowed[k] for z in possible)==(not P)
        signatures={};fs=M[k].annihilator();xs=M[k].generators
        for z in possible:
            T=Ts[z]
            key=tuple(dot(q.f,matvec(T,q.x,m),m) for q in P)
            leak=tuple(tuple(dot(f,matvec(T,x,m),m) for f in fs) for x in xs)
            assert key not in signatures or signatures[key]==leak
            signatures[key]=leak
        if B:
            T,q=B
            assert preserves(T,S[i],m) and preserves(T,S[j],m)
            assert all(not any(matvec(T,x,m)) for x in H)
            assert not preserves(T,S[k],m)
            assert dot(q.f,matvec(T,q.x,m),m)!=0
        probe_checks+=1
    print('probe fixture passed',flush=True)
print('structural',{'classification_pairs':classification,'implication_checks':implications,'hull_checks':hull_checks,'enumerated_operators':operators,'probe_checks':probe_checks},flush=True)

counts={'systems':0,'rounds':0,'scalar_queries':0,'conditional_digits':0,'conditional_full_digits':0,'receipt_checks':0,'stage_checks':0,'strictly_smaller_than_full_operator':0}
for rep in range(60):
    p,e,d=rng.choice([(2,1,3),(2,2,2),(2,3,2),(3,1,2)])
    m=p**e; n=1+rep%3
    Ts=[tuple(tuple(rng.randrange(m) for _ in range(d)) for _ in range(d)) for _ in range(n)]
    seed=Module(d,m,[tuple(rng.randrange(m) for _ in range(d))])
    known=[]
    for T in Ts:
        x=tuple(rng.randrange(m) for _ in range(d))
        H=[(Probe(x,unit(d,i)).coefficients(m),matvec(T,x,m)[i]) for i in range(d)] if rep%2 else []
        if rep%5==0:
            # Known homogeneous invariance constraints are also valid prior probes.
            K=closure(span([tuple(rng.randrange(m) for _ in range(d))],d,m),[T],d,m)
            H.extend((q.coefficients(m),0) for q in boundary(Module(d,m,K)))
        known.append(H)
        size=Transcript(d*d,m,H).module.size
        q=m**(d*d)//size
        while q>1:
            assert q%p==0;q//=p;counts['conditional_full_digits']+=1
    def oracle(T):return lambda x,f:dot(f,matvec(T,x,m),m)
    M,info=acquire(seed,[oracle(T) for T in Ts],p,e,known)
    assert elements(replay(seed,[oracle(T) for T in Ts],p,e,info['steps'],known))==elements(M)
    counts['receipt_checks']+=1
    S=elements(seed)
    for step in info['steps']:
        direct=span([*S,*(matvec(T,x,m) for T in Ts for x in S)],d,m)
        for T,(observed,lifts) in zip(Ts,step):
            assert all(answer==dot(q.f,matvec(T,q.x,m),m) for q,answer in observed)
            for x,y in lifts:
                assert x in S and tuple((a-b)%m for a,b in zip(matvec(T,x,m),y)) in S
        lifted=span([*S,*(y for _,lifts in step for x,y in lifts)],d,m)
        assert direct==lifted
        S=direct;counts['stage_checks']+=1
    assert elements(M)==closure(elements(seed),Ts,d,m)==S
    assert all(q<=e*d*d for q in info['queries'])
    counts['systems']+=1;counts['rounds']+=len(info['steps']);counts['scalar_queries']+=sum(info['queries']);counts['conditional_digits']+=sum(info['digits'])
    counts['strictly_smaller_than_full_operator']+=int(sum(info['queries'])<n*d*d)
print('acquisition',counts,flush=True)
M=Module(2,8,[(2,0),(0,4)]);N=Module(2,8,[(4,0)])
assert M.size!=N.size and elements(normalized(M,2,3)[0])==elements(N)
D=Module(2,4,[(1,0)]);T=((0,0),(1,0))
R,info=acquire(D,[lambda x,f:dot(f,matvec(T,x,4),4)],2,2)
assert R.size==16 and sum(info['queries'])==1 and not boundary(R)
# Reject a fabricated return, an incomplete boundary, a wrong coset lift,
# and a missing terminal invariant certificate.
for bad in [[ [ ([(q,(y+1)%4) for q,y in info['steps'][0][0][0]], info['steps'][0][0][1]) ] ]+info['steps'][1:],
            [[([],info['steps'][0][0][1])]]+info['steps'][1:],
            [[(info['steps'][0][0][0],[(x,(0,0)) for x,y in info['steps'][0][0][1]])]]+info['steps'][1:],
            info['steps'][:-1]]:
    try:
        replay(D,[lambda x,f:dot(f,matvec(T,x,4),4)],2,2,bad)
        raise AssertionError('malformed receipt accepted')
    except ValueError:pass
print('malformed_receipts_rejected',4)
lines=[Module(2,3,[v]) for v in [(1,0),(0,1),(1,1),(1,2)]]
C=prior_chart(2,3,lines[:3]);assert not plan(lines[3],C,3)
try:
    Transcript(2,4,[((2,0),1)]);raise AssertionError('inconsistent transcript accepted')
except ValueError:pass
# Conditional possible-return counts: enumerate every operator in (Z/4)^2.
# Use arbitrary scalar probes with nontrivial torsion and prior values.
m=4;p=2;d=2
Ts=list(product(range(m),repeat=d*d));conditional_checks=0
for _ in range(40):
    actual=rng.choice(Ts);Q=Transcript(d*d,m);possible=Ts
    for _ in range(8):
        x=tuple(rng.randrange(m) for _ in range(d*d));y=dot(x,actual,m)
        vals={dot(x,z,m) for z in possible}
        order=Q.record(x,y)
        assert order==len(vals)
        new=[z for z in possible if dot(x,z,m)==y]
        assert len(possible)==order*len(new)
        possible=new;conditional_checks+=1
    assert Q.module.size*len(possible)==m**(d*d)
print('conditional_return_checks',conditional_checks)
print('boundaries passed; seconds' ,round(time.monotonic()-start,3),flush=True)
