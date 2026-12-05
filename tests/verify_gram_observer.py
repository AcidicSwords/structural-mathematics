"""Independent exhaustive-factor and arithmetic checks of the Gram compiler."""
import sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from itertools import product
from random import Random
from math import comb
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
from gram_observer import (Detector, RowSpan, compress, grid, lift, mm, vp,
                           membership, compile_observer, verify_observer, apply_rows)

rng=Random(48129);start=time.monotonic()
def matrix(n,k,m):return tuple(tuple(rng.randrange(m) for _ in range(k)) for _ in range(n))
def eyeport(n,k):return tuple(tuple(int(i==j) for j in range(k)) for i in range(n))
# Independent enumeration for the compact torsion row chart.
row_checks=0
for p,e,n in [(2,1,4),(2,2,3),(2,3,2),(3,2,2)]:
    m=p**e
    for trial in range(30):
        S={(0,)*n};B=RowSpan(p,e,n)
        for _ in range(6):
            v=tuple(rng.randrange(m) for _ in range(n));fresh=v not in S
            assert B.add(v)==fresh
            S={tuple((x+a*y)%m for x,y in zip(s,v)) for s in S for a in range(m)}
            for x in product(range(m),repeat=n):
                assert B.contains(x)==(x in S);row_checks+=1
print('compact row span',row_checks,flush=True)
# Row operations provide an actual common lift, including nonunit ports.
lifts=0
for p,e in [(2,1),(2,3),(3,2)]:
    m=p**e
    for _ in range(50):
        n=rng.randrange(1,8);ports=[matrix(n,rng.randrange(1,4),m) for _ in range(3)]
        Q,k,ops=compress(ports,p,e);Y=matrix(2,k,m);Z=lift(Y,n,ops,m)
        for P,P1 in zip(ports,Q):
            expected=mm(Y,P1,m) if k else tuple((0,)*len(P[0]) for _ in Y)
            assert mm(Z,P,m)==expected;lifts+=1
print('actual port lifts',lifts,flush=True)
# Full polynomial-function table: exact grid rank, cardinality and sharp count.
grid_cases=0;grid_rows=0
for p,e,n,D in [(2,1,3,4),(2,2,2,4),(2,3,2,5),(3,1,2,5),(3,2,1,8)]:
    m=p**e;G=list(grid(n,D,p,e));allpts=list(product(range(m),repeat=n))
    exps=[a for a in product(range(D+1),repeat=n) if sum(a)<=D]
    def mon(x,a):
        z=1
        for u,v in zip(x,a):z=z*pow(u,v,m)%m
        return z
    A=Matrix([[mon(x,a) for a in exps] for x in allpts]);C=Matrix([[mon(x,a) for a in exps] for x in G])
    def invariants(M):
        S=smith_normal_form(M,domain=ZZ);return sorted(min(e,vp(abs(int(S[i,i])),p)) for i in range(min(S.shape)) if S[i,i] and vp(abs(int(S[i,i])),p)<e)
    aa=invariants(A);cc=invariants(C)
    predicted=sorted(sum(vp(j,p) for i in a for j in range(1,i+1)) for a in G)
    assert aa==cc==predicted and len(G)==len(aa)
    grid_cases+=1;grid_rows+=len(G)
print('polynomial grids',grid_cases,grid_rows,flush=True)
# Independent finite-state partition refinement on the factor source. No lifted
# polynomial state or shared acquisition routine is used in this oracle.
counts=dict(systems=0,states=0,step_checks=0,word_checks=0,pair_checks=0,zero_detectors=0,source_pulls=0,evaluations=0,strict_module_checks=0)
def signature_labels(rows):
    ids={};return [ids.setdefault(r,len(ids)) for r in rows]
def verify_case(n,rho,p,e,actions,seeds):
    m=p**e
    B,O,T,s=compile_observer(actions,seeds,rho,p,e,limit=200000)
    assert verify_observer(actions,seeds,rho,p,e,B,O,T,limit=200000)
    states=[tuple(v[i*n:(i+1)*n] for i in range(rho)) for v in product(range(m),repeat=n*rho)]
    si={z:i for i,z in enumerate(states)}
    def direct(f,Z):
        X=mm(tuple(zip(*Z)),Z,m);G=mm(tuple(zip(*f.port)),mm(X,f.port,m),m)
        return sum(c*__import__('math').prod(G[i][j] for i,j in terms) for c,terms in f.terms)%m
    out=[tuple(direct(f,Z) for f in seeds) for Z in states]
    nexts=[[si[mm(Z,A,m)] for Z in states] for A in actions]
    classes=signature_labels(out)
    while True:
        new=signature_labels([(classes[i],*(classes[a[i]] for a in nexts)) for i in range(len(states))])
        if len(set(new))==len(set(classes)):break
        classes=new
    codes=[tuple(direct(f,Z) for f in B) for Z in states]
    assert signature_labels(codes)==classes
    # Compare with entire function vectors, independently check minimality of
    # the returned module generating list using Smith form.
    if B:
        D=smith_normal_form(Matrix(codes),domain=ZZ)
        assert sum(bool(D[i,i]%m) for i in range(min(D.shape)))==len(B)
        counts['strict_module_checks']+=1
    for i,q in enumerate(codes):
        assert apply_rows(O,q,m)==out[i]
        for a,U in enumerate(T):
            assert apply_rows(U,q,m)==codes[nexts[a][i]];counts['step_checks']+=1
    for _ in range(20):
        j=rng.randrange(len(states));q=codes[j]
        for _ in range(6):
            a=rng.randrange(len(actions));j=nexts[a][j];q=apply_rows(T[a],q,m)
        assert apply_rows(O,q,m)==out[j];counts['word_checks']+=1
    counts['systems']+=1;counts['states']+=len(states);counts['source_pulls']+=s['source_pulls'];counts['evaluations']+=s['evaluations']
    counts['pair_checks']+=len(states) # partition labels compare all classes, not all pairs
    counts['zero_detectors']+=sum(not any(row[i] for row in out) for i in range(len(seeds)))
    return B,O,T,s,len(set(classes))
for trial in range(32):
    n,rho,p,e=rng.choice([(2,1,2,2),(2,1,2,3),(2,2,2,1),(3,1,2,1),(2,1,3,1),(2,1,3,2)])
    m=p**e;actions=[matrix(n,n,m) for _ in range(2)]
    w=2 if trial%3==0 else 1
    terms=tuple((rng.randrange(m),tuple((rng.randrange(w),rng.randrange(w)) for _ in range(rng.randrange(1,3)))) for _ in range(2))
    seeds=[Detector(matrix(n,w,m),terms),Detector(matrix(n,1,m),((1,((0,0),)),))]
    verify_case(n,rho,p,e,actions,seeds)
# Gram rank identity, and nonunit arithmetic identity which fails at higher precision.
P=eyeport(2,2);I=eyeport(2,2)
det=Detector(P,((1,((0,0),(1,1))),(-1,((0,1),(0,1)))))
B,O,T,s,classes=verify_case(2,1,2,3,[I],[det]);assert not B and classes==1
B,O,T,s,classes=verify_case(2,2,2,1,[I],[det]);assert B and classes==2
f=Detector(eyeport(2,1),((1,((0,0),(0,0))),(-1,((0,0),))))
for e in (1,2,3):
    B,O,T,s,classes=verify_case(2,1,2,e,[I],[f]);assert bool(B)==(e==3)
# A separating membership obstruction has actual shared factor points.
p,e,rho=2,2,1;f=Detector(eyeport(2,1),((1,((0,0),)),));g=Detector(((0,),(1,)),f.terms)
c,points=membership([f],g,rho,p,e)
assert c is None and all(not all((a*f.evaluate(Z,4)-g.evaluate(Z,4))%4==0 for Z in points) for a in range(4))
print('small full-state',counts,flush=True)
# Large ambient source with small invariant port, noncommuting action and
# higher-degree correlated observations. Extend source but not observer chart.
n=96;p=2;e=2;m=4;rho=1
A0=((1,1,0),(0,1,1),(0,0,1));A1=((1,0,0),(1,1,0),(0,1,1))
assert mm(A0,A1,m)!=mm(A1,A0,m)
def extend(A):
    return tuple(tuple(A[i][j] if i<3 and j<3 else 0 if j<3 else rng.randrange(m) for j in range(n)) for i in range(n))
As=[extend(A0),extend(A1)]
terms=((1,((0,0),(0,0))),)
seed=Detector(eyeport(n,1),terms)
B,O,T,s=compile_observer(As,[seed],rho,p,e,limit=100000)
assert verify_observer(As,[seed],rho,p,e,B,O,T,limit=100000)
assert s['max_variables']<=3 and len(B)<=7
for _ in range(16):
    Z=matrix(rho,n,m);q=tuple(f.evaluate(Z,m) for f in B)
    for _ in range(12):
        a=rng.randrange(2);Z=mm(Z,As[a],m);q=apply_rows(T[a],q,m)
    assert apply_rows(O,q,m)==(seed.evaluate(Z,m),)
# Rank-one factor degree four vs symmetric ambient Gram degree two.
print('large port',{'ambient_n':n,'gram_coordinates':n*(n+1)//2,'full_gram_degree_2_monomials':comb(n*(n+1)//2+2,2),'factor_degree_4_monomials':comb(n+4,4),'retained':len(B),'stats':s},flush=True)
# Negative receipts and cap: change actual source tag, output and transition.
from dataclasses import replace
bad=[replace(B[0],seed=999)]+B[1:]
assert not verify_observer(As,[seed],rho,p,e,bad,O,T)
wrong=[tuple((x+int(i==0))%m for i,x in enumerate(O[0]))]
assert not verify_observer(As,[seed],rho,p,e,B,wrong,T)
try:compile_observer(As,[seed],rho,p,e,limit=0);raise AssertionError('cap accepted')
except RuntimeError:pass
# More important than a small invariant port: the port orbit has n independent
# modular directions, but the fourth-power receiver needs only one function.
n=128;p,e,rho=2,2,1;m=p**e
A=tuple(tuple(int(i==j==0)+2*int(i==1 and j==0)+int(j>0 and i==1+j%(n-1)) for j in range(n)) for i in range(n))
# hidden cycle maps j to j+1, with n-1 to 1
P=eyeport(n,1); f=Detector(P,((1,((0,0),(0,0))),))
portspan=RowSpan(p,e,n);v=P;portspan.add(tuple(row[0] for row in v))
for _ in range(n-1):
    old=v;v=mm(A,v,m)
    portspan.add(tuple(row[0] for row in v))
    j=_+1
    assert tuple((a[0]-b[0])%m for a,b in zip(v,old))==tuple(2*int(i==j) for i in range(n))
assert len(portspan.piv)==n
B,O,T,s=compile_observer([A],[f],rho,p,e)
assert len(B)==1 and s['max_variables']<=2 and T==[[(1,)]]
assert verify_observer([A],[f],rho,p,e,B,O,T)
for _ in range(10):
    Z=matrix(rho,n,m);before=f.evaluate(Z,m)
    for _ in range(8):Z=mm(Z,A,m)
    assert f.evaluate(Z,m)==before
print('large latent orbit',{'ambient_n':n,'port_generators':len(portspan.piv),'retained':len(B),'stats':s},flush=True)
# Same edit at precision 5 really breaks the old functional equivalence.
A=((1,0),(2,1));f=Detector(eyeport(2,1),((1,((0,0),(0,0))),));g=f.pull(A,0,32)
c,points=membership([f],g,1,2,5);assert c is None
assert f.evaluate(((1,1),),32)==1 and g.evaluate(((1,1),),32)==17
assert all(not all((a*f.evaluate(Z,32)-g.evaluate(Z,32))%32==0 for Z in points) for a in range(32))
print('higher precision breaker',{'modulus':32,'before':1,'after':17},flush=True)
print('negative receipts',3,'seconds',round(time.monotonic()-start,3),flush=True)
# Semantic dependence vs linear dependence, and the raised-precision mask.
from gram_observer import semantic_breaker,verify_polynomial_decoder,factorial_order
f=Detector(((1,),),((1,((0,0),)),));g=Detector(f.port,((1,((0,0),(0,0))),))
assert membership([f],g,1,5,1)[0] is None
assert semantic_breaker([f],g,1,5,1) is None
assert verify_polynomial_decoder([f],g,[(1,(0,0))],1,5,1)
assert not verify_polynomial_decoder([f],g,[(1,(0,))],1,5,1)
mask_checks=0
for p,e,h in [(2,1,3),(3,1,2),(2,2,2),(2,3,1),(3,2,1)]:
    m=p**e;b=e*h*factorial_order(m-1,p);cut=p**(b+e)
    for d in product(range(-m,m),repeat=h):
        v=1
        for x in d:
            for r in range(1,m):v=v*pow(x-r,e,cut)%cut
        for y in range(m):
            assert (y*v%cut==0)==(any(x%m for x in d) or y==0);mask_checks+=1
sem_checks=0;dec_checks=0
for _ in range(40):
    p,e,n=rng.choice([(2,1,2),(2,2,2),(3,1,2)])
    m=p**e;fs=[Detector(matrix(n,1,m),((1,((0,0),)),)) for _ in range(2)]
    g=Detector(matrix(n,1,m),((1,((0,0),(0,0))),))
    vals={};broken=False
    for z in product(range(m),repeat=n):
        Z=(z,);q=tuple(f.evaluate(Z,m) for f in fs);v=g.evaluate(Z,m)
        if q in vals and vals[q]!=v:broken=True
        vals[q]=v
    w=semantic_breaker(fs,g,1,p,e,limit=100000)
    assert (w is not None)==broken
    if w:
        a,b=w;assert all(f.evaluate(a,m)==f.evaluate(b,m) for f in fs) and g.evaluate(a,m)!=g.evaluate(b,m)
    # Explicit nonlinear decoder using shared factor, not independent blocks.
    g2=Detector(fs[0].port,((1,((0,0),(0,0))),))
    assert verify_polynomial_decoder(fs,g2,[(1,(0,0))],1,p,e)
    sem_checks+=1;dec_checks+=1
print('semantic dependency',{'mask_checks':mask_checks,'independent_pair_oracles':sem_checks,'polynomial_decoders':dec_checks},flush=True)
# Exponential module/algebra separation: all diagonal bits and one degree-k
# product, permutations generated by a cycle and a swap. Verify all distinct
# monomials by independent rank and the source-bound polynomial decoders.
from itertools import combinations
n=6;k=3;m=3;p=3;e=1
B=[Detector(tuple((int(i==j),) for i in range(n)),((1,((0,0),)),)) for j in range(n)]
subs=list(combinations(range(n),k));products=[]
for J in subs:
    P=tuple(tuple(int(i==j) for j in J) for i in range(n))
    g=Detector(P,((1,tuple((i,i) for i in range(k))),))
    assert verify_polynomial_decoder(B,g,[(1,J)],1,p,e);products.append(g)
rows=[tuple(f.evaluate((z,),m) for f in B+products) for z in product(range(2),repeat=n)]
S=smith_normal_form(Matrix(rows),domain=ZZ)
assert sum(bool(S[i,i]%m) for i in range(min(S.shape)))==n+len(subs)
print('nonlinear algebra gain',{'n':n,'degree':k,'linear_module_generators':n+len(subs),'semantic_coordinates':n,'certified_decoders':len(subs)},flush=True)
# One integer orbit chart, then exact function-module counts at every modulus.
from math import gcd,prod
from sympy import eye
from sympy.matrices.normalforms import hermite_normal_form
G=[(x,y) for x in range(5) for y in range(5-x)]
E=Matrix([[(x+2*j*y)**4 for j in range(5)] for x,y in G])
S=smith_normal_form(E,domain=ZZ);sigmas=[abs(int(S[i,i])) for i in range(5)]
assert sigmas==[1,16,16,576,2304]
for m in (2,4,8,16,32,3,9,6,12):
    actual=Matrix([[pow(x+2*j*y,4,m) for x,y in product(range(m),repeat=2)] for j in range(m)])
    H=hermite_normal_form((m*eye(m)).row_join(actual))
    assert m**m//abs(int(H.det()))==prod(m//gcd(m,s) for s in sigmas)
print('all-modulus word chart',{'smith_factors':sigmas,'complete_modulus_checks':9},flush=True)
# Force the reduced grid branch, including a raised-precision mask with a
# constant retained function (rather than only the exhaustive pair fallback).
from itertools import product
P=eyeport(4,4)
f=Detector(P,((1,((0,0),)),));g=Detector(P,((1,((1,1),)),))
assert comb(8+6,6)<3**8
assert semantic_breaker([f],f,1,3,1) is None
w=semantic_breaker([f],g,1,3,1);assert w is not None
assert f.evaluate(w[0],3)==f.evaluate(w[1],3) and g.evaluate(w[0],3)!=g.evaluate(w[1],3)
P=eyeport(3,3);constant=Detector(P,((1,()),));g=Detector(P,((1,((0,0),)),))
assert comb(6+2,2)<4**6
assert semantic_breaker([constant],constant,1,2,2) is None
w=semantic_breaker([constant],g,1,2,2);assert w is not None
assert g.evaluate(w[0],4)!=g.evaluate(w[1],4)
print('semantic grid path checks',4,flush=True)
# Exact decoder synthesis; semantic sufficiency over a ring need not imply
# polynomial descent. Check the full finite arithmetic degree cutoff.
from gram_observer import (synthesize_decoder,verify_newton_decoder,
                           evaluate_newton_decoder,decoder_degree_bound)
f=Detector(((1,),),((2,((0,0),)),));g=Detector(f.port,((1,((0,0),)),))
assert semantic_breaker([f],g,1,2,2) is None
L=decoder_degree_bound(1,2,2);assert L==3
c,points=synthesize_decoder([f],g,1,2,2,L);assert c is None
for coeff in product(range(4),repeat=4):
    assert any(sum(a*pow(f.evaluate(Z,4),j,4) for j,a in enumerate(coeff))%4!=g.evaluate(Z,4) for Z in points)
f=Detector(((1,),),((1,((0,0),)),));g=Detector(f.port,((1,((0,0),(0,0))),))
assert synthesize_decoder([f],g,1,5,1,1)[0] is None
c,_=synthesize_decoder([f],g,1,5,1,2);assert c is not None and verify_newton_decoder([f],g,c,1,5,1)
checks=0
for _ in range(30):
    p,e=rng.choice([(2,2),(3,1),(2,3)])
    m=p**e;n=2;P,Q=matrix(n,1,m),matrix(n,1,m)
    fs=[Detector(P,((1,((0,0),)),)),Detector(Q,((1,((0,0),)),))]
    g=Detector(tuple(a+b for a,b in zip(P,Q)),((1,((0,0),(1,1))),(2,((1,1),))))
    c,_=synthesize_decoder(fs,g,1,p,e,2);assert c is not None
    assert verify_newton_decoder(fs,g,c,1,p,e)
    for z in product(range(m),repeat=n):
        Z=(z,);assert evaluate_newton_decoder(c,tuple(f.evaluate(Z,m) for f in fs),m)==g.evaluate(Z,m);checks+=1
try:synthesize_decoder([f],g,1,5,1,2,max_terms=0);raise AssertionError('term cap accepted')
except RuntimeError:pass
print('decoder synthesis',{'systems':30,'full_factor_checks':checks,'torsion_no_polynomial_decoder':True,'degree_two_not_one':True},flush=True)
