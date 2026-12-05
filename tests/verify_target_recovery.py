"""Independent finite tensor, deformation and cone checks; no general SAT benchmark."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from itertools import product
from math import comb,prod
from random import Random
from fractions import Fraction as F
from target_recovery import (target_value,calibrate,verify_breaker,verify_cube,
    random_calibration,cone_certificate,copy_map,first_refutation)
rng=Random(7081)

def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]=(c[i+j]+u*v)%p
    return c

def jets(a,spec,p):return tuple(sum(c*comb(i,j)*pow(t,i-j,p) for i,c in enumerate(a) if i>=j)%p for t,j in spec)

def tensor(n,occ,P,p):
    b=len(occ);deg=max(len(a) for row in P for a in row)-1
    C=[[0]*(b*deg+1) for _ in range(2**b)]
    for x in product((0,1),repeat=n):
        forms=[[sum(a[i]*v for a,v in zip(row,x))%p for i in range(deg+1)] for row in P]
        for k,beta in enumerate(product((0,1),repeat=b)):
            a=[1]
            for y,bit in zip(forms,beta):
                a=mul(a,y if bit else [(1-y[0])%p]+[-v%p for v in y[1:]],p)
            C[k]=[(u+v)%p for u,v in zip(C[k],a)]
    return C

def probe(n,P,z,spec,p):
    deg=len(P[0][0])-1;A=[0]*(len(z)*deg+1)
    for x in product((0,1),repeat=n):
        a=[1]
        for row,w in zip(P,z):
            y=[sum(t[i]*v for t,v in zip(row,x))%p for i in range(deg+1)]
            a=mul(a,[(1+(w-1)*y[0])%p]+[(w-1)*v%p for v in y[1:]],p)
        A=[(u+v)%p for u,v in zip(A,a)]
    return jets(A,spec,p)

checks=0;success=0;failure=0;weighted=0;prob=0
for trial in range(48):
    n=rng.randrange(1,4);b=rng.randrange(1,6);p=rng.choice([3,5,101]);D=rng.randrange(1,3)
    occ=tuple(rng.randrange(n) for _ in range(b))
    P=[[(int(v==w),)+tuple(rng.randrange(p) for _ in range(D)) for w in range(n)] for v in occ]
    spec=[(1,j) for j in range(b*D+1)] if trial%3==0 else [(1,0),(2,0)]
    q=len(spec);C=tensor(n,occ,P,p);T=[jets(a,spec,p) for a in C]
    oracle=lambda z:probe(n,P,z,spec,p)
    for _ in range(5):
        z=tuple(rng.randrange(p) for _ in occ)
        weights=[prod(w for w,e in zip(z,beta) if e)%p for beta in product((0,1),repeat=b)]
        assert target_value(n,occ,z,p)==sum(w*a[0] for w,a in zip(weights,C))%p
        assert oracle(z)==tuple(sum(w*t[j] for w,t in zip(weights,T))%p for j in range(q));checks+=1
    R=calibrate(n,occ,q,p,oracle,product((0,1),repeat=b))
    if R['status']=='candidate':
        a=R['coefficients'];assert verify_cube(n,occ,p,oracle,a)
        assert all(sum(c*d for c,d in zip(a,t))%p==f[0] for t,f in zip(T,C));success+=1
        # Arbitrary local truth tables (not just separable occurrence probes).
        for _ in range(4):
            cut=rng.randrange(b+1);u=[rng.randrange(p) for _ in range(2**cut)];v=[rng.randrange(p) for _ in range(2**(b-cut))]
            weights=[x*y%p for x in u for y in v]
            assert sum(w*f[0] for w,f in zip(weights,C))%p==sum(c*sum(w*t[j] for w,t in zip(weights,T)) for j,c in enumerate(a))%p;weighted+=1
    else:
        assert verify_breaker(n,occ,q,p,oracle,R['breaker']);failure+=1
    if p==101:
        X=random_calibration(n,occ,q,p,oracle,rng,validation=5)
        if X['status']=='probabilistic':assert verify_cube(n,occ,p,oracle,X['coefficients'])
        elif X['status']=='inconsistent':assert verify_breaker(n,occ,q,p,oracle,X['breaker'])
        else:assert first_refutation(n,occ,p,oracle,X['coefficients'],[X['witness']]) is not None
        prob+=1
print('deformation',dict(systems=48,probe_checks=checks,exact_success=success,exact_breakers=failure,arbitrary_local_table_checks=weighted,random_trials=prob),flush=True)
# Universal source-family recovery from four nonzero copy-map nodes. At each
# node product probes factor by the input coordinate, even though arbitrary
# local weights may be coupled. Algebraic coverage identity proves equality.
n=48;occ=tuple(v for v in range(n) for _ in range(2));p=65537
maps=[]
for pair in ((0,1),(0,2),(1,2),(0,1,2)):
    m=list(range(n))
    for j in pair:m[j]=pair[0]
    maps.append(tuple(m))
def oracle(z):return tuple(target_value(n,tuple(m[v] for v in occ),z,p) for m in maps)
R=random_calibration(n,occ,4,p,oracle,rng,validation=6)
expected=(pow(2,-1,p),)*3+(-pow(2,-1,p)%p,)
assert R['status']=='probabilistic' and R['coefficients']==expected
for beta in product((0,1),repeat=3):
    counts=[2*int(beta[a]==beta[b]) for a,b in ((0,1),(0,2),(1,2))]+[4*int(len(set(beta))==1)]
    assert sum(a*b for a,b in zip(expected,counts))%p==1
# Without the fourth measurement no exact universal recovery (prove via
# the two-copy coefficient tensor on the three-variable subsystem).
o=(0,0,1,1,2,2);small=lambda z:tuple(target_value(3,tuple(m[v] for v in o),z,p) for m in maps[:3])
R0=calibrate(3,o,3,p,small,product((0,1),repeat=6));assert R0['status']=='inconsistent' and verify_breaker(3,o,3,p,small,R0['breaker'])
print('copy cover',dict(variables=n,occurrences=len(occ),implicit_tensor_coordinates=2**len(occ),calibration_samples=R['samples'],coefficients=expected,validation=6),flush=True)
# Cone alternatives, including zero-only recovery but not exact recovery.
from sympy import Matrix
cases=[([(0,1),(1,0),(1,0)],[0,1,2]), ([(0,2),(0,1)],[0,1]), ([(1,0),(-1,0)],[1,1]), ([(1,2)],[0])]
for _ in range(120):
    q=rng.randrange(1,4);s=rng.randrange(1,7)
    cases.append(([tuple(rng.randrange(-2,3) for _ in range(q)) for _ in range(s)],[rng.randrange(3) for _ in range(s)]))
cc={'surrogate':0,'collision':0}
for M,t in cases:
    Z=Matrix(M).T;R=cone_certificate(M,t);cc[R['status']]+=1
    if R['status']=='surrogate':
        u=Matrix(R['coefficients']).T*Z
        assert all((a==0 if b==0 else a>=1) for a,b in zip(u,t))
    else:
        a,b=Matrix(R['positive']),Matrix(R['zero']);assert all(x>=0 for x in list(a)+list(b)) and Z*a==Z*b
        assert (Matrix(t).T*a)[0]>0 and (Matrix(t).T*b)[0]==0
assert cone_certificate(*cases[0])['status']=='surrogate'
print('cone certificates',cc,flush=True)
# Exhaustively compare the repeated-occurrence rigidity law with actual
# nonnegative coefficient tensors, over rational linear row maps.
rows=[(F(0),F(0)),(F(1),F(0)),(F(0),F(1)),(F(1,2),F(0)),(F(0),F(1,2)),(F(1,2),F(1,2))]
o=(0,0,1,1);count=0;permitted=0
for P in product(rows,repeat=4):
    support=set()
    for x in product((0,1),repeat=2):
        y=[sum(a*b for a,b in zip(r,x)) for r in P]
        support.update(beta for beta in product((0,1),repeat=4) if prod(v if b else 1-v for b,v in zip(beta,y))>0)
    good=all(beta[0]==beta[1] and beta[2]==beta[3] for beta in support)
    A=copy_map(2,o,P);assert (A is not False)==good
    if good:permitted+=1
    count+=1
print('positive row rigidity',dict(cases=count,diagonal_supported=permitted),flush=True)
# Malformed and capped certificates are not accepted.
try:verify_cube(3,o,p,lambda z:(),(),cap=1);raise AssertionError('cap accepted')
except RuntimeError:pass
assert not verify_breaker(3,(0,1,2),3,p,lambda z:(0,0,0),[])
print('all assertions passed')

# Exact Gram acquisition on copy maps: compare with literal coefficient vectors.
from collections import Counter
from target_recovery import copy_overlap,exact_copy_recovery
n=3;maps3=list(product((None,0,1,2),repeat=n))
def outputs(m):
    return Counter(tuple(0 if v is None else x[v] for v in m) for x in product((0,1),repeat=len(m)))
D=[outputs(m) for m in maps3];overlap_checks=0
for i,a in enumerate(maps3):
    for j,b in enumerate(maps3):
        assert copy_overlap(a,b)==sum(c*D[j][k] for k,c in D[i].items());overlap_checks+=1
exact=exact_copy_recovery(maps,48)
assert exact['status']=='exact' and exact['coefficients']==(F(1,2),F(1,2),F(1,2),F(-1,2))
negative=exact_copy_recovery(maps[:3],48);assert negative['status']=='no_relation' and negative['residual_norm_squared']>0
assert exact_copy_recovery([],48)['status']=='no_relation'
print('exact Gram',dict(overlap_checks=overlap_checks,large_coefficients=str(exact['coefficients']),three_node_residual=str(negative['residual_norm_squared'])),flush=True)
# Zero measurements, including all-zero and positive-target cones.
assert cone_certificate([(),()],[0,0])['status']=='surrogate'
R=cone_certificate([(),()],[0,1]);assert R['status']=='collision'
print('all additional assertions passed')
