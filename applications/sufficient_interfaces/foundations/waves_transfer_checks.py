"""Exact checks supporting waves_transfer.md. Not a formal proof checker."""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import json
import sympy as sp

report = {"method": "exact rational arithmetic and symbolic identities",
          "scope": "finite algebraic checks; analytic theorems are proved in waves_transfer.md",
          "checks": []}

def record(name, count, details):
    report["checks"].append({"name": name, "passed_cases": count, "details": details})

def matmul(A,B):
    return [[sum((x*y for x,y in zip(row,col)), F(0))
             for col in zip(*B)] for row in A]
def matadd(A,B):
    return [[x+y for x,y in zip(ar,br)] for ar,br in zip(A,B)]
def matsub(A,B):
    return [[x-y for x,y in zip(ar,br)] for ar,br in zip(A,B)]
def ident(n):
    return [[F(i==j) for j in range(n)] for i in range(n)]
def power(A,m):
    out=ident(len(A))
    for _ in range(m): out=matmul(out,A)
    return out
def tr(A): return sum((A[k][k] for k in range(len(A))),F(0))
def transfer_matrix(a,b,N):
    return [[F(comb(k,j),3**k)*(a+b*(-1)**(k-j)) if j<=k else F(0)
             for k in range(N)] for j in range(N)]

N=9
weights=[(F(1,2),F(1,2)),(F(3,4),F(1,4)),(F(2),F(3)),(F(2),F(-2))]
casecount=0
for a,b in weights:
    L=transfer_matrix(a,b,N)
    c=a+b
    for m in range(1,9):
        assert tr(power(L,m))==sum((c**m/F(3**(k*m)) for k in range(N)),F(0))
        casecount+=1
record("triangular transfer matrix and trace of powers",casecount,
       {"degree_cutoff":N,"weights":[[str(a),str(b)] for a,b in weights]})

def primitive(w):
    n=len(w)
    return all(w != w[:d]*(n//d) for d in range(1,n) if n%d==0)
def rotation_min(w):
    return min(w[k:]+w[:k] for k in range(len(w)))
cycles={n:sorted({rotation_min(w) for w in product((0,1),repeat=n) if primitive(w)})
        for n in range(1,9)}
assert [len(cycles[n]) for n in range(1,9)]==[2,1,2,3,6,9,18,30]
record("primitive binary cycle enumeration",8,
       {str(n):len(cycles[n]) for n in cycles})
casecount=0
for a,b in weights:
    for m in range(1,9):
        word_weight_sum=F(0)
        for w in product((0,1),repeat=m):
            slope,shift,weight=F(1),F(0),F(1)
            for digit in w:
                sign=1 if digit==0 else -1
                slope,shift=slope/3,(shift+sign)/3
                weight*=a if digit==0 else b
            assert slope==F(1,3**m)
            fixed=shift/(1-slope)
            assert abs(fixed)<=F(1,2)
            word_weight_sum+=weight
        assert word_weight_sum==(a+b)**m
        periodic_sum=F(0)
        for ell in range(1,m+1):
            if m%ell: continue
            for w in cycles[ell]:
                weight=F(1)
                for digit in w: weight*=a if digit==0 else b
                periodic_sum += ell*weight**(m//ell)/(1-F(1,3**m))
        assert periodic_sum==(a+b)**m/(1-F(1,3**m))
        casecount+=1
record("periodic-word fixed-point traces and primitive-cycle denominator",casecount,
       {"maximum_word_length":8,"denominator":"1-3^(-m)"})

for a,b in weights[:2]:
    mean=(a-b)/2
    L=transfer_matrix(a,b,2)
    vec=[[-mean],[F(1)]]
    assert matmul(L,vec)==[[-mean/3],[F(1,3)]]
assert tr(transfer_matrix(*weights[0],N))==tr(transfer_matrix(*weights[1],N))
record("same spectrum with different stationary means",2,
       {"bias_one_half_mean":"0","bias_three_quarters_mean":"1/4"})

p,q=F(17),F(12)
ell2=p*p+q*q
Av=[[p/ell2,q/ell2],[-q,p]]
assert Av[0][0]*Av[1][1]-Av[0][1]*Av[1][0]==1
assert matmul(Av,[[p],[q]])==[[F(1)],[F(0)]]
# The area of a bent pair of segments cannot become zero under determinant one.
u,v=[[F(1)],[F(0)]],[[F(0)],[F(1)]]
Au,Avv=matmul(Av,u),matmul(Av,v)
assert Au[0][0]*Avv[1][0]-Au[1][0]*Avv[0][0]==1
record("endpoint lens determinant, normalized displacement, retained noncollinearity",3,
       {"endpoint":[17,12],"squared_displacement":433})

a,alpha=F(1,2),F(3,4)
Sigma=[[1/(2*a),alpha/(2*a)],[alpha/(2*a),(a*a+alpha*alpha)/(2*a)]]
assert Sigma[0][0]*Sigma[1][1]-Sigma[0][1]**2==F(1,4)
M=[[F(-3,5),F(4,5)],[F(-4,5),F(-3,5)]]
Mt=[list(col) for col in zip(*M)]
out=matmul(matmul(M,Sigma),Mt)
assert out[0][0]==a/(2*(1+alpha*alpha))
assert out[0][0]*out[1][1]-out[0][1]**2==F(1,4)
record("finite-energy Gaussian covariance and focus width",3,
       {"a":str(a),"alpha":str(alpha),"focused_variance":str(out[0][0])})

z=sp.symbols("z",positive=True)
lam=sp.symbols("lambda",nonzero=True)
def schwarz(P):
    return sp.cancel(sp.diff(P,z,3)/sp.diff(P,z)
                     -sp.Rational(3,2)*(sp.diff(P,z,2)/sp.diff(P,z))**2)
for n in range(1,9):
    P=z**n
    assert sp.simplify(schwarz(P)+(n*n-1)/(2*z*z))==0
    ld=-sp.Rational(n-1,2)/z+sp.I*lam*n*z**(n-1)
    Q=lam**2*n*n*z**(2*n-2)-sp.Rational(n*n-1,4)/z**2
    assert sp.simplify(sp.diff(ld,z)+ld**2+Q)==0
P=z**3+2*z
R=(z+1)/(z+2)
assert schwarz(R)==0
assert sp.simplify(schwarz(P.subs(z,R))
                   -sp.diff(R,z)**2*schwarz(P).subs(z,R)-schwarz(R))==0
record("Schwarzian monomial wave and chain identities",18,
       {"monomial_degrees":list(range(1,9)),"chain_maps":["z^3+2z","(z+1)/(z+2)"]})

L=[[F(1,3),F(1,7),F(0)],[F(0),F(1,4),F(1,5)],[F(1,9),F(0),F(1,6)]]
T=[[F(1,8),F(1,11)],[F(1,13),F(1,10)]]
A=[[F(1),F(2),F(0)],[F(0),F(1),F(-1)]]
E=matsub(matmul(A,L),matmul(T,A))
for m in range(1,7):
    left=matsub(matmul(A,power(L,m)),matmul(power(T,m),A))
    right=[[F(0) for _ in range(3)] for _ in range(2)]
    for j in range(m):
        right=matadd(right,matmul(matmul(power(T,m-1-j),E),power(L,j)))
    assert left==right
record("representation residual telescoping identity",6,{"rectangular_intertwiner":"2 by 3"})

report["all_passed"]=True
moment_records = {}
for a,b in weights[:2]:
    moments = [F(1)]
    for n in range(1,N):
        moments.append(sum((F(comb(n,k))*moments[k]*(a+b*(-1)**(n-k))
                            for k in range(n)), F(0))/(3**n-1))
    assert matmul([moments],transfer_matrix(a,b,N)) == [moments]
    assert moments[1] == (a-b)/2
    if a == b:
        assert moments[2] == F(1,8)
        assert moments[4] == F(7,320)
    moment_records[str(a)] = [str(x) for x in moments]
record("forced invariant moments and stationary dual eigenvector",2*N+4,
       {"moments_by_positive_branch_weight":moment_records})
report["total_cases"]=sum(row["passed_cases"] for row in report["checks"])
target=Path(__file__).with_name("waves_transfer_checks.json")
target.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"all_passed":True,"total_cases":report["total_cases"],"output":str(target)}))

