"""Independent exact-cover and finite-affine oracles for JP.33-36."""
from itertools import product
from functools import lru_cache
from random import Random
from fractions import Fraction
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"src"))
from integer_attainment import (HOLE,HOLE_FRACTION,HOLE_SIGNED,incidence,rows,
    single_defect,rref,collision_chart,arrangement_count,solve_collision)


def covers(n,E,one=False):
    M=[(1<<a)|(1<<(n+b))|(1<<(2*n+c)) for a,b,c in E]
    I=[[] for _ in range(3*n)]
    for j,m in enumerate(M):
        for i in range(3*n):
            if m>>i&1:I[i].append(j)
    @lru_cache(None)
    def go(s):
        if not s:return () if one else 1
        t=s;best=None
        while t:
            z=t&-t;t-=z
            C=[j for j in I[z.bit_length()-1] if M[j]&s==M[j]]
            if not C:return None if one else 0
            if best is None or len(C)<len(best):best=C
        if one:
            for j in best:
                tail=go(s^M[j])
                if tail is not None:return (j,)+tail
            return None
        return sum(go(s^M[j]) for j in best)
    return go((1<<(3*n))-1)


assert incidence(3,HOLE,HOLE_SIGNED)==(1,)*9
assert incidence(3,HOLE,HOLE_FRACTION)==(1,)*9 and min(HOLE_FRACTION)>0
assert covers(3,HOLE)==0
from sympy import Matrix
A=Matrix([[int(t[v//3]==v%3) for t in HOLE] for v in range(9)])
assert A[[0,1,2,3,4,6,7],[0,1,2,3,5,6,7]].det()==1

def lifted(n,T):
    D=single_defect(n,T);N,E,u=D["n"],D["edges"],D["signed"]
    a=covers(n,T);assert covers(N,E)==a
    assert sum(x<0 for x in u)==1 and set(u)<={-1,0,1}
    f=u.index(-1);p=tuple(x%2 for x in u)
    sums=incidence(N,E,p)
    assert sorted(sums)==[1]*(3*N-3)+[3]*3
    if a:
        M=set(covers(n,T,one=True))
        v=tuple(int(j in M) for j in range(len(T)))+(0,)*(3*n)+(1,)*(2*n-1)+(1,0,0,0,1,0,0,0)+(1,1)
        assert incidence(N,E,v)==(1,)*(3*N)
        g=tuple(x-y for x,y in zip(v,u))
        assert set(g)<={-1,0,1} and g[f]==1 and sum(bool(x) for x in g)==6*n+8
        assert incidence(N,E,g)==(0,)*(3*N)
    return a,D

rng=Random(222);checks=yes=0
for n in (1,2,3):
    E=list(product(range(n),repeat=3))
    inputs=([E[j] for j in range(len(E)) if mask>>j&1] for mask in range(1<<len(E))) if n<=2 else (rng.sample(E,rng.randrange(len(E)+1)) for _ in range(100))
    for T in inputs:
        a,_=lifted(n,T);checks+=1;yes+=bool(a)
print("parsimonious reduction",checks,yes,flush=True)
rng=Random(9864);regular=0;yes=0
for n in (3,4,5):
    done=0
    while done<35:
        a=[i for i in range(n) for _ in range(3)]
        b=a[:];c=a[:];rng.shuffle(b);rng.shuffle(c);T=sorted(zip(a,b,c))
        if len(set(T))<len(T):continue
        a,D=lifted(n,T);assert D["fraction"] is not None
        assert min(D["fraction"])>=Fraction(1,14)
        assert max(map(len,rows(D["n"],D["edges"])))<=4
        regular+=1;done+=1;yes+=bool(a)
print("regular promise instances",regular,"SAT",yes,"UNSAT",regular-yes,flush=True)

rng=Random(314159);small=[]
for n in (1,2):
    E=list(product(range(n),repeat=3))
    small.extend((n,[E[j] for j in range(len(E)) if mask>>j&1]) for mask in range(1<<len(E)))
for n in (3,4):
    E=list(product(range(n),repeat=3))
    small.extend((n,rng.sample(E,rng.randrange(min(12,len(E))+1))) for _ in range(50))
yes=quotients=peak=low_precision=0
for n,T in small:
    want=covers(n,T);R=solve_collision(n,T,cap=4096);D=solve_collision(n,T,cap=4096,decision=True)
    assert R["count"]==want and D["status"]==("SAT" if want else "UNSAT")
    if want:
        assert incidence(n,T,D["witness"])==(1,)*(3*n)
        low_precision+=bool(D["precisions"]) and max(D["precisions"])<=2
    yes+=bool(want);peak=max(peak,R.get("peak",0))
    C=collision_chart(n,T,False)
    if C is not None and C["rank"]<=8:
        v,_=arrangement_count(C["rank"],C["flats"],cap=4096)
        assert v*(1<<(C["d"]-C["rank"]))==want
        quotients+=1
print("collision systems",len(small),"SAT",yes,"quotient comparisons",quotients,"peak",peak,"low precision",low_precision,flush=True)

rng=Random(8432);flat_checks=mod_checks=pruning=0
for _ in range(160):
    d=rng.randrange(0,8);flats=[]
    for i in range(rng.randrange(0,10)):
        F=rref([rng.randrange(1<<(d+1)) for _ in range(rng.randrange(1,3))],d)
        if F is not None:flats.append(F)
    base=rref([rng.randrange(1<<(d+1)) for _ in range(rng.randrange(3))],d)
    if base is None:continue
    mask=(1<<d)-1
    def inside(t,Q):return all((t&(z&mask)).bit_count()%2==z>>d for z in Q)
    want=sum(inside(t,base) and not any(inside(t,F) for F in flats) for t in range(1<<d))
    c,p=arrangement_count(d,flats,base);assert c==want;flat_checks+=1
    for e in range(1,d+3):
        v,q=arrangement_count(d,flats,base,e)
        assert v==want%(1<<e);mod_checks+=1;pruning+=q<p
print("affine arrangements",flat_checks,"modular checks",mod_checks,"smaller peaks",pruning,flush=True)

for copies in (1,4,8):
    T=[tuple(2*j+v for v in e) for j in range(copies) for e in product((0,1),repeat=3)]
    D=single_defect(2*copies,T);R=solve_collision(D["n"],D["edges"],cap=4096)
    P=solve_collision(D["n"],D["edges"],cap=4096,decision=True)
    assert R["count"]==4**copies and P["status"]=="SAT"
    assert R["component_rank"]==4 and R["rank"]==4*copies
    print("connected fixture",copies,D["n"],len(D["edges"]),R["rank"],R["peak"],R["count"],P["peak"],flush=True)
assert solve_collision(2,list(product((0,1),repeat=3)),cap=1)["status"]=="UNRESOLVED"
print("all exact assertions passed",flush=True)

from integer_attainment import HOLE2,HOLE2_FRACTION,HOLE2_SIGNED,HOLE2_COVERS
assert incidence(3,HOLE2,HOLE2_SIGNED)==(1,)*9
assert incidence(3,HOLE2,HOLE2_FRACTION)==(1,)*9 and min(HOLE2_FRACTION)==Fraction(1,5)
assert covers(3,HOLE2)==0
for k,g in zip((2,3),HOLE2_COVERS):assert incidence(3,HOLE2,g)==(k,)*9
A=Matrix([[int(t[v//3]==v%3) for t in HOLE2] for v in range(9)])
assert A[[0,1,2,3,4,6,7],list(range(7))].det()==-1
checks=positive=0
rng=Random(222)
for n in (1,2,3):
    E=list(product(range(n),repeat=3))
    inputs=([E[j] for j in range(len(E)) if mask>>j&1] for mask in range(1<<len(E))) if n<=2 else (rng.sample(E,rng.randrange(len(E)+1)) for _ in range(100))
    for T in inputs:
        D=single_defect(n,T,conductor_two=True);N=D["n"];S=D["edges"]
        a=covers(n,T);assert covers(N,S)==a
        for k,g in zip((2,3),D["dilations"]):assert incidence(N,S,g)==(k,)*(3*N) and min(g)>=0
        u=D["signed"];assert sum(v<0 for v in u)==1 and min(u)==-1
        if a:
            M=set(covers(n,T,one=True))
            v=tuple(int(j in M) for j in range(len(T)))+(0,)*(3*n)+(1,)*(2*n-1)+tuple(int(j in D["gate_pair"]) for j in range(D["gate_size"]))+(1,1)
            assert incidence(N,S,v)==(1,)*(3*N)
            assert sum(x!=y for x,y in zip(v,u))==6*n+4
        checks+=1;positive+=bool(a)
print("conductor-two reduction",checks,"SAT",positive,flush=True)
rng=Random(9864);regular=0;yes=0
for n in (3,4,5):
    done=0
    while done<35:
        a=[i for i in range(n) for _ in range(3)]
        b=a[:];c=a[:];rng.shuffle(b);rng.shuffle(c);T=sorted(zip(a,b,c))
        if len(set(T))<len(T):continue
        D=single_defect(n,T,conductor_two=True)
        a=covers(n,T);assert covers(D["n"],D["edges"])==a
        assert min(D["fraction"])>=Fraction(1,10)
        assert max(map(len,rows(D["n"],D["edges"])))<=4
        regular+=1;done+=1;yes+=bool(a)
print("conductor-two regular",regular,"SAT",yes,"UNSAT",regular-yes,flush=True)
print("all conductor-two assertions passed",flush=True)
