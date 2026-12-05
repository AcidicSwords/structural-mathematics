import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from jet_ports import *
from itertools import product
from random import Random
rng=Random(20261205)
checks=0;rankchecks=0
# random jet matrices with arbitrary torsion and some deliberately factored.
for p in (2,3,5,101):
    for J in (1,2,4,6):
        R=Jets(p,J)
        def rand():return tuple(rng.randrange(p) for _ in range(J))
        for i in range(10):
            m,n=rng.randrange(1,6),rng.randrange(1,6)
            D=[[rand() for _ in range(n)] for _ in range(m)]
            if i%2:D=[[R.mul(R.z(1),x) for x in row] for row in D]
            w,L,B=smith_ports(D,R)
            assert tuple(sorted(w))==w;rankchecks+=1
# Independent brute force of local sums and product, including small characteristic.
for p in (2,3,5,101):
    for _ in range(30):
        J=rng.randrange(2,5);R=Jets(p,J);s=rng.randrange(1,3);w=tuple(rng.randrange(1,J+1) for _ in range(s));I=indices(w,J);zero=(0,)*s
        groups=[]
        for g in range(rng.randrange(1,4)):
            states=[]
            for j in range(rng.randrange(1,4)):
                F={a:tuple(0 if i<degree(a,w) else rng.randrange(p) for i in range(J)) for a in I}
                x=tuple(tuple(rng.randrange(p) for _ in range(J)) for _ in range(s))
                states.append((F,x))
            groups.append(states)
        want=R.zero
        for choice in product(*groups):
            Y=tuple(R.sum(x[i] for _,x in choice) for i in range(s));v=R.one
            for F,_ in choice:v=R.mul(v,evaluate(F,Y,R))
            want=R.add(want,v)
        assert contract(groups,w,R)==want;checks+=1
print('random exact', {'smith_reconstructions':rankchecks,'moment_contracts':checks})
# Rank-one moving port; all coefficients span q independent directions.
p,J,n=101,9,48;R=Jets(p,J);q=J-1
D=[[R.z(i+1) if i<q else R.zero for i in range(n)] for j in range(n)]
w,L,B=smith_ports(D,R);assert w==(1,)
groups=[]
for j in range(n):
    groups.append([({(0,):R.c(1+x),(1,):L[j][0]},(R.scale(B[0][j],x),)) for x in (0,1)])
got=contract(groups,w,R)
# Independent reference: enumerate first q coordinates and Hamming-weight
# classes of the remaining n-q; direct polynomial multiplication only.
want=R.zero
for x in product((0,1),repeat=q):
    Y=R.sum(R.scale(R.z(i+1),b) for i,b in enumerate(x))
    a=R.one
    for b in x:a=R.mul(a,R.add(R.c(1+b),Y))
    for h in range(n-q+1):
        v=a
        for i in range(n-q):v=R.mul(v,R.add(R.c(1+int(i<h)),Y))
        want=R.add(want,R.scale(v,comb(n-q,h)))
assert got==want
print('moving-port fixture',{'n':n,'J':J,'coefficient_span':q,'smith_weights':w,'moment_indices':len(indices(w,J)),'all_assignment_count':2**n,'local_states':2*n,'result':got})
# Bad graded certificate cannot be accepted.
try:contract([[({(1,):R.one},(R.one,))]],(1,),R);raise AssertionError('bad grade accepted')
except ValueError:pass
print('all passed')
# Independent determinant valuation budget across moving decompositions.
from itertools import permutations

def det(A,R):
    ans=R.zero;n=len(A)
    for perm in permutations(range(n)):
        v=R.one
        for i,j in enumerate(perm):v=R.mul(v,A[i][j])
        sign=(-1)**sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
        ans=R.add(ans,R.scale(v,sign))
    return ans

def shift(coeff,t,R):
    return tuple(sum(coeff[i]*comb(i,j)*pow(t,i-j,R.p) for i in range(j,len(coeff)))%R.p for j in range(R.J))
checks=budget_checks=0
for trial in range(30):
    n=6;k=3;d=3;p=101;R=Jets(p,k*d+1)
    # Two rows per variable, each original row is its unit coordinate.
    src=[[tuple([int(i//2==j)]+[rng.randrange(p) for _ in range(d)]) for j in range(n)] for i in range(2*n)]
    selected=sorted(rng.sample(range(n),k));rr=[2*j+rng.randrange(2) for j in selected]
    total=0
    for t in (1,2,3,4):
        P=[[shift(x,t,R) for x in row] for row in src]
        labels=[rng.randrange(3) for _ in range(n)];owners=[rng.randrange(3) for _ in rr]
        A=[[P[i][j] for j in selected] for i in rr]
        D=[[P[i][j] if owners[a]!=labels[j] else R.zero for j in selected] for a,i in enumerate(rr)]
        w,L,B=smith_ports(D,R)
        empty=sum(all(o!=labels[j] for j in selected) for o in owners)
        order=R.val(det(A,R));total+=order
        for a in (1,2,4):
            lower=a*max(0,empty-sum(s<a for s in w))
            assert order>=lower;checks+=1
    assert total<=k*d;budget_checks+=1
print('moving-cut checks',{'valuation_inequalities':checks,'total_degree_budgets':budget_checks})
# Random known factorizations: Smith grades dominate any supplied grades.
checks=0
for p in (2,3,101):
    R=Jets(p,5)
    for trial in range(20):
        w=tuple(sorted(rng.randrange(0,R.J) for _ in range(3)))
        A=[[R.mul(R.z(v),tuple(rng.randrange(p) for _ in range(R.J))) for v in w] for i in range(4)]
        B=[[tuple(rng.randrange(p) for _ in range(R.J)) for j in range(5)] for i in w]
        D=R.mm(A,B);got,_,_=smith_ports(D,R)
        assert len(got)<=len(w) and all(a>=b for a,b in zip(got,w));checks+=1
print('Smith minimal grades',checks)
# Nontrivial valuation equality, not merely random nonsingular minors.
p=101;R=Jets(p,13);degrees=[(1,2),(2,1),(3,0),(0,3)]
P=[]
for a,b in degrees:
    f=R.one
    for _ in range(a):f=R.mul(f,R.add(R.one,R.neg(R.z(1))))
    for _ in range(b):f=R.mul(f,R.add(R.one,R.scale(R.z(1),-pow(2,-1,p))))
    P.append(f)
for t,j in [(1,0),(2,1)]:
    A=[[shift(P[i],t,R) if i==k else R.zero for k in range(4)] for i in range(4)]
    w,_,_=smith_ports(A,R)
    assert w==tuple(sorted(x[j] for x in degrees))
    assert R.val(det(A,R))==sum(w)
    for a in (1,2,3,4):assert R.val(det(A,R))>=a*(4-sum(s<a for s in w))
print('nontrivial determinant orders',2)
