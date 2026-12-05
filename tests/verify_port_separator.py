"""Independent finite-source checks; no full factor enumeration in producer."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from port_separator import solve,circuit_code,dot,Frame
from itertools import product
from collections import Counter
from random import Random
from math import prod
from time import monotonic

rng=Random(2712026);start=monotonic()
def unit(n,i):return tuple(int(i==j) for j in range(n))
def evaluate(gates,x):
    z=list(x)
    for g in gates:z.append(z[g[1]]&z[g[2]] if g[0]=='and' else 1-z[g[1]])
    return z[-1]
# AG.08: exact circuit-SAT iff semantic nonclosure; supplied decoder iff UNSAT.
circuit_checks=0;sat_cases=0;unsat_cases=0;decoder_cases=0
for t in range(80):
    n=2;gates=[]
    if t%4==0:gates=[('not',0),('and',0,2)]
    elif t%4==1:gates=[('and',0,1)]
    else:
        for j in range(rng.randrange(1,5)):
            k=n+j;gates.append(('and',rng.randrange(k),rng.randrange(k)) if rng.randrange(2) else ('not',rng.randrange(k)))
    sat=any(evaluate(gates,x) for x in product(range(2),repeat=n))
    d,Q,T,D=circuit_code(gates,n)
    fibers={};bad=False;decoder_ok=True
    for z in product(range(2),repeat=d):
        q=Q(z);after=Q(T(z))
        if q in fibers and fibers[q]!=after:bad=True
        fibers[q]=after
        decoder_ok &= (D(q)==z[-2]);decoder_cases+=1
        assert T(T(z))==z
    assert bad==sat and decoder_ok==(not sat)
    circuit_checks+=1;sat_cases+=int(sat);unsat_cases+=int(not sat)
print('hardness reduction',dict(circuits=circuit_checks,sat=sat_cases,unsat=unsat_cases,decoder_factor_checks=decoder_cases),flush=True)
# Arbitrary linear ports, arbitrary local tables, independent full-source oracle.
checks=0;states=0;witnesses=0;branches=0
for t in range(72):
    p,n,rho=rng.choice([(2,4,1),(2,3,2),(3,3,1),(2,3,1)])
    ports=[];tests=[]
    for j in range(1+rng.randrange(5)):
        k=rng.randrange(1,4)
        P=tuple(tuple(rng.randrange(p) for _ in range(n)) for _ in range(k));ports.append(P)
        table={a:(None if rng.randrange(4)==0 else rng.randrange(p)) for a in product(range(p),repeat=k*rho)}
        tests.append(lambda Y,table=table:table[tuple(x for row in Y for x in row)])
    C,W,s=solve(ports,tests,n,rho,p,limit=100000)
    direct=Counter()
    for a in product(range(p),repeat=n*rho):
        Z=tuple(a[i*n:(i+1)*n] for i in range(rho));states+=1
        vals=[f(tuple(tuple(dot(z,v,p) for v in P) for z in Z)) for P,f in zip(ports,tests)]
        if all(x is not None for x in vals):direct[sum(vals)%p]+=1
    assert C==dict(direct)
    assert set(W)==set(C)
    checks+=1;witnesses+=len(W);branches+=s['compatible_joins']
print('separator',dict(systems=checks,full_factor_states=states,nonempty_residue_witnesses=witnesses,compatible_joins=branches),flush=True)
# Dense invertible change of coordinates of a chain. Each local port is dense,
# but only one direction is shared between opposite sides of each edge.
# Count alternating assignments and certify a witness without enumerating 2^n.
n=32;p=2;rho=1
# I+all-ones is invertible in characteristic 2 for even n, inverse itself.
V=[tuple(int(i!=j) for i in range(n)) for j in range(n)]
assert len(Frame(V,n,p).rows)==n
ports=[(V[i],V[i+1]) for i in range(n-1)]
tests=[lambda Y:0 if Y[0][0]!=Y[0][1] else None for _ in ports]
C,W,s=solve(ports,tests,n,rho,p,limit=100000)
assert C=={0:2} and s['max_boundary']<=2 and s['max_join_dimension']<=3
print('dense chain',dict(n=n,ambient_states=2**n,solutions=C[0],**s),flush=True)
# Additive check: sums of consecutive quadratic Gram-like terms modulo p.
# For F2, z_i z_{i+1} is a product of diagonal Gram entries.  Compare
# against an independent two-state scalar transfer recursion, not full factors.
tests=[lambda Y:Y[0][0]*Y[0][1] for _ in ports]
C,W,s=solve(ports,tests,n,rho,p,limit=100000)
D={(b,0):1 for b in range(2)}
for i in range(n-1):
    E=Counter()
    for (b,q),c in D.items():
        for a in range(2):E[a,q^(a*b)]+=c
    D=E
assert C=={q:sum(D[b,q] for b in range(2)) for q in range(2)}
print('dense quadratic sum',dict(counts=C,**s),flush=True)
# Universal boundary lower witness: inside/outside arbitrary predicates on
# their attained shared functional values can distinguish every boundary row.
# Also validate factor extension and rejection for cap/duplicate tree leaves.
try:solve(ports,tests,n,rho,p,limit=0);raise AssertionError('cap accepted')
except RuntimeError:pass
try:solve(ports[:2],tests[:2],n,rho,p,tree=(0,0));raise AssertionError('duplicate accepted')
except ValueError:pass
print('seconds',round(monotonic()-start,3),flush=True)
# Semantic dependency with two actual common factors. Compare full fibers.
from port_separator import semantic_separator,learn_decoder
checks=0;separated=0
for t in range(36):
    p,n,rho=rng.choice([(2,3,1),(3,2,1),(2,2,2)])
    ports=[];functions=[]
    for j in range(3):
        k=1+rng.randrange(2)
        ports.append(tuple(tuple(rng.randrange(p) for _ in range(n)) for _ in range(k)))
        functions.append(lambda Y:sum(row[0]*row[-1] for row in Y)%p)
    table={};bad=False
    for a in product(range(p),repeat=n*rho):
        Z=tuple(a[i*n:(i+1)*n] for i in range(rho))
        vals=tuple(f(tuple(tuple(dot(z,v,p) for v in P) for z in Z)) for P,f in zip(ports,functions))
        if vals[:-1] in table and table[vals[:-1]]!=vals[-1]:bad=True
        table[vals[:-1]]=vals[-1]
    pair,s=semantic_separator(ports,functions,n,rho,p)
    assert (pair is not None)==bad
    checks+=1;separated+=int(bad)
print('semantic separator',dict(systems=checks,separated=separated),flush=True)
# Check decoder acquisition and negative witnesses against exhaustive scalar
# coefficients on small systems; no rank-grid construction in the learner.
checks=0;good=0;samples=0
for t in range(48):
    p,n,rho=rng.choice([(2,3,1),(3,2,1)])
    h=3;ports=[];fs=[]
    for j in range(h+1):
        ports.append(tuple(tuple(rng.randrange(p) for _ in range(n)) for _ in range(2)))
        fs.append(lambda Y:Y[0][0]*Y[0][1]%p)
    if t%3==0:ports[-1]=ports[0]
    c,pts,s=learn_decoder(ports,fs,[0,1,2,-1],h,n,rho,p)
    def row(Z):return [f(tuple(tuple(dot(z,v,p) for v in P) for z in Z)) for P,f in zip(ports,fs)]
    rows=[row((z,)) for z in product(range(p),repeat=n)]
    valid=[a for a in product(range(p),repeat=h) if all(dot(a,r[:h],p)==r[h] for r in rows)]
    assert (c is not None)==bool(valid)
    if c is None:
        assert not any(all(dot(a,row(Z)[:h],p)==row(Z)[h] for Z in pts) for a in product(range(p),repeat=h))
    else:assert c in valid
    checks+=1;good+=int(c is not None);samples+=len(pts)
print('decoder oracle',dict(systems=checks,positive=good,samples=samples),flush=True)
# Target is a sum of local nonlinear terms. Recover its coefficients from
# actual source witnesses in a dense n=24 frame, not the 2^24 factor domain.
n=24;h=n-1;p=2
V=[tuple(int(i!=j) for i in range(n)) for j in range(n)]
ports=[];fs=[];roles=[];expected=tuple(int(i%3==0) for i in range(h))
for i in range(h):
    ports.append((V[i],V[i+1]));fs.append(lambda Y:Y[0][0]*Y[0][1]);roles.append(i)
    if expected[i]:
        ports.append((V[i],V[i+1]));fs.append(lambda Y:Y[0][0]*Y[0][1]);roles.append(-1)
c,pts,s=learn_decoder(ports,fs,roles,h,n,1,p,limit=100000)
assert c==expected
print('dense decoder',dict(ambient_states=2**n,unknown_coefficients=h,**s),flush=True)
# Arithmetic gluing theorem: all attained characters on the modules, including
# torsion and composite moduli. This is an exhaustive reference, NOT the field
# producer silently operating over a nonfield.
def module(vs,n,m):
    S={(0,)*n}
    for v in vs:
        S={tuple((a+k*b)%m for a,b in zip(x,v)) for x in S for k in range(m)}
    return S
ring_checks=0;ring_pairs=0
for trial in range(48):
    m=rng.choice([4,6,8]);n=2
    ambient=list(product(range(m),repeat=n))
    A,B,O=[module([rng.choice(ambient) for _ in range(1+rng.randrange(2))],n,m) for _ in range(3)]
    AB=module(A|B,n,m);J=A&B;IA=A&module(B|O,n,m);IB=B&module(A|O,n,m);IP=AB&O
    assert IA&IB==J and IP<=module(IA|IB,n,m)
    def profiles(M):
        return {tuple(dot(z,v,m) for v in sorted(M)):z for z in ambient}
    def key(z,M):return tuple(dot(z,v,m) for v in sorted(M))
    LA,LB,L=profiles(A),profiles(B),profiles(AB)
    assert len(LA)==len(A) and len(LB)==len(B) and len(L)==len(AB)
    counts=Counter((key(z,A),key(z,B)) for z in L.values())
    for a,x in LA.items():
        for b,y in LB.items():
            assert counts[a,b]==int(key(x,J)==key(y,J));ring_pairs+=1
    assert len(profiles(module(IA|IB,n,m)))==len(IA)*len(IB)//len(J)
    ring_checks+=1
print('ring gluing',dict(systems=ring_checks,compatible_character_checks=ring_pairs),flush=True)
# Odd-field Gram interface: compare all possible Gram extensions by one fresh
# port against the (Gram matrix, kernel) signature. No Witt oracle is used.
gram_checks=0;classes=0;raw=0
for p,rho,b in [(3,1,2),(3,2,2),(3,3,1),(5,2,1)]:
    vectors=list(product(range(p),repeat=rho));coeff=list(product(range(p),repeat=b))
    signature_to_profile={};profile_to_signature={}
    for cols in product(vectors,repeat=b):
        G=tuple(dot(x,y,p) for i,x in enumerate(cols) for y in cols[i:])
        K=tuple(c for c in coeff if all(sum(a*v[i] for a,v in zip(c,cols))%p==0 for i in range(rho)))
        profile=(G,frozenset(tuple(dot(x,y,p) for x in cols)+(dot(y,y,p),) for y in vectors))
        signature=(G,K)
        assert signature_to_profile.setdefault(signature,profile)==profile
        assert profile_to_signature.setdefault(profile,signature)==signature
        gram_checks+=1
    raw+=len(vectors)**b;classes+=len(signature_to_profile)
    print('Gram interface',dict(p=p,rho=rho,boundary=b,raw=len(vectors)**b,classes=len(signature_to_profile)),flush=True)
# Isotropic nonzero vector over F3^3 has Gram value zero just like zero;
# a fresh test port exposes the missing kernel distinction.
assert dot((1,1,1),(1,1,1),3)==0 and dot((1,1,1),(1,0,0),3)==1
print('Gram extension profiles',dict(comparisons=gram_checks,raw=raw,classes=classes),flush=True)
