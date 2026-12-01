"""Exact finite-field / p-adic operator compression reference.
Prime residue fields, integral integer basis data. No floating point.
Finite enumeration is resource-capped; no claim of efficient general search.
"""
from itertools import product, combinations
from fractions import Fraction
from math import inf
from sympy import Matrix, Poly, Symbol
from sympy.ntheory import isprime
from sympy.matrices.normalforms import hermite_normal_form


def need(x,msg):
    if not x: raise ValueError(msg)

def prime(p): need(type(p) is int and isprime(p),'prime required')
def vp(x,p):
    x=Fraction(x)
    if not x:return inf
    def v(n):
        n=abs(n);k=0
        while n%p==0:n//=p;k+=1
        return k
    return v(x.numerator)-v(x.denominator)

def rref(rows,p,n):
    A=[list(map(lambda x:int(x)%p,r)) for r in rows];i=0; piv=[]
    for j in range(n):
        t=next((t for t in range(i,len(A)) if A[t][j]),None)
        if t is None:continue
        A[i],A[t]=A[t],A[i];c=pow(A[i][j],-1,p);A[i]=[c*x%p for x in A[i]]
        for t in range(len(A)):
            if t!=i:
                c=A[t][j];A[t]=[(x-c*y)%p for x,y in zip(A[t],A[i])]
        piv.append(j);i+=1
        if i==len(A):break
    return tuple(tuple(r) for r in A[:i]),tuple(piv)

def subspaces(n,d,p):
    """All d-dimensional row spaces, once, via canonical RREF."""
    for piv in combinations(range(n),d):
        free=[(i,j) for i,t in enumerate(piv) for j in range(t+1,n) if j not in piv]
        for v in product(range(p),repeat=len(free)):
            A=[[int(j==t) for j in range(n)] for t in piv]
            for (i,j),x in zip(free,v):A[i][j]=x
            yield tuple(map(tuple,A))

def normalize(v,p):
    z=next((x%p for x in v if x%p),0)
    need(z!=0,'nonzero direction required');c=pow(z,-1,p)
    return tuple(c*x%p for x in v)

def dot(x,y):return sum(a*b for a,b in zip(x,y))

def mm(A,B,a,b,c,mod=None):
    z=tuple(sum(A[i*b+j]*B[j*c+k] for j in range(b)) for i in range(a) for k in range(c))
    return z if mod is None else tuple(x%mod for x in z)

def trans(A,a,b):return tuple(A[i*b+j] for j in range(b) for i in range(a))

class Field:
    """F_p[X]/f, f monic irreducible, coefficients in ascending order."""
    def __init__(self,p,f):
        prime(p);need(len(f)>=2 and f[-1]==1 and all(type(x) is int and 0<=x<p for x in f),'monic polynomial')
        x=Symbol('x');need(Poly(sum(c*x**i for i,c in enumerate(f)),x,modulus=p).is_irreducible,'reducible modulus')
        self.p=p;self.f=tuple(f);self.n=len(f)-1;self.basis=[tuple(int(i==j) for i in range(self.n)) for j in range(self.n)]
    def mul(self,u,v):
        p=self.p;n=self.n;z=[0]*(2*n-1)
        for i,x in enumerate(u):
            for j,y in enumerate(v):z[i+j]=(z[i+j]+x*y)%p
        for i in range(2*n-2,n-1,-1):
            for j in range(n):z[i-n+j]=(z[i-n+j]-z[i]*self.f[j])%p
        return tuple(z[:n])
    def power(self,u,k):
        z=self.basis[0]
        while k:
            if k&1:z=self.mul(z,u)
            k//=2
            if k:u=self.mul(u,u)
        return z

def optimal_full(p,a,b,k,f):
    """k*max(a,b) generators, explicit lifts of linearized interpolation maps."""
    need(1<=k<=min(a,b),'probe rank');F=Field(p,f);need(F.n==max(a,b),'extension degree')
    if a>b:return [trans(A,b,a) for A in optimal_full(p,b,a,k,f)]
    out=[]
    for j in range(k):
        rows=[F.power(x,p**j) for x in F.basis[:a]]
        for c in F.basis:out.append(tuple(z for x in rows for z in F.mul(c,x)))
    need(len(rref(out,p,a*b)[0])==k*b,'independence');return out

def full_basis(n):return [tuple(int(i==j) for i in range(n)) for j in range(n)]

def factors(a,b,k,q,cap):
    # Every integral rank <= k functional factors through O^k (Smith form).
    # Enumeration of factors mod q covers exactly the reductions of such tests.
    count=q**(k*(a+b));need(count<=cap,'factor enumeration budget exceeded')
    right=list(product(range(q),repeat=k*b))
    for X in product(range(q),repeat=a*k):
        for Y in right:
            Z=mm(X,Y,a,k,b,q)
            if any(Z):yield Z

def sandwich(S,p,a,b,e):
    """Integral basis S contains p^e Mat; exact coordinate inverse check."""
    prime(p);n=a*b;need(type(e) is int and e>=0,'precision exponent')
    need(len(S)==n and all(len(x)==n and all(type(v) is int for v in x) for x in S),'full integral square basis')
    A=Matrix(S);need(A.det()!=0,'dependent basis')
    need(all(vp(x,p)>=0 for x in p**e*A.inv()),'invalid sandwich exponent')
    return A

def direction_chart(S,p,a,b,k,e,cap=2_000_000):
    """Return exact projective normalized dual directions and actual integer tests.
    Z uses entrywise pairing (transpose of trace test). Integers in factors give
    exact rank <= k lifts. Primitive tests suffice; duplicate residues merged.
    """
    need(1<=k<=min(a,b),'probe rank');sandwich(S,p,a,b,e);q=p**(e+1);D={};seen=set()
    need(q**(k*(a+b))<=cap,'factor enumeration budget exceeded')
    # Primitive Z modulo q; actual product factors, not arbitrary matrices of vanishing minors mod q.
    right=list(product(range(q),repeat=k*b))
    for X in product(range(q),repeat=a*k):
        for Y in right:
            Z=mm(X,Y,a,k,b,q)
            if Z in seen or not any(x%p for x in Z):continue
            seen.add(Z);c=tuple(dot(Z,s)%q for s in S);m=min(vp(x,p) for x in c)
            need(m<=e,'sandwich violation');d=normalize([x//p**m for x in c],p)
            D.setdefault(d,{'test':mm(X,Y,a,k,b),'order':m})
    return D

def avoids(U,D,p):return all(any(dot(u,d)%p for u in U) for d in D)

def smallest(D,p,n,cap=2_000_000):
    """Exhaustive exact minimum over residue subspaces. Refuse on budget."""
    count=0
    for d in range(n+1):
        for U in subspaces(n,d,p):
            count+=1;need(count<=cap,'subspace search budget exceeded')
            if avoids(U,D,p):return U,count
    raise AssertionError('full coefficient space always succeeds')

def lift(U,S):return [tuple(sum(c*s[j] for c,s in zip(u,S)) for j in range(len(S[0]))) for u in U]

def inclusion_test(A,S,p,a,b,k,e,cap=2_000_000):
    """A integral matrix belongs to Ref_k(S), given verified full sandwich."""
    sandwich(S,p,a,b,e);need(len(A)==a*b and all(type(x) is int for x in A),'integral operator')
    q=p**(e+1)
    for Z in set(factors(a,b,k,q,cap)):
        if not any(x%p for x in Z):continue
        m=min(vp(dot(Z,s)%q,p) for s in S)
        if dot(Z,A)%p**m:return False
    return True

def hull_basis(S,p,a,b,k,e,cap=2_000_000):
    """Full-rank source; exact largest equivalent module, integer lifts.
    Compute once, not a polynomial-time algorithm. All candidates in Mat(O)
    because coordinate tests are protected. HNF gives integer lattice containing
    p^e Z^n, hence correct localization at p.
    """
    sandwich(S,p,a,b,e);n=a*b;q=p**(e+1);g=p**e
    need(g**n<=cap,'hull residue budget exceeded')
    tests=[]
    for Z in set(factors(a,b,k,q,cap)):
        if any(x%p for x in Z):
            m=min(vp(dot(Z,s)%q,p) for s in S)
            if m:tests.append((Z,p**m))
    rows=[tuple(g*x for x in z) for z in full_basis(n)]
    for A in product(range(g),repeat=n):
        if any(A) and all(dot(Z,A)%h==0 for Z,h in tests):rows.append(A)
    H=hermite_normal_form(Matrix(rows).T).T
    return [tuple(map(int,row)) for row in H.tolist()]


def minval(rows,p):return min((vp(x,p) for A in rows for x in A),default=inf)

def word_module(layers,p,d):
    """Finite word product basis over Z_p for rational matrices; no scaling tags.
    HNF over cleared denominators, enough for exact min valuation (not optimized).
    """
    from math import lcm
    B=[tuple(int(i==j) for i in range(d) for j in range(d))]
    for L in layers:
        C=[mm(A,X,d,d,d) for A in B for X in L]
        if not C:return []
        den=lcm(*(Fraction(x).denominator for row in C for x in row))
        H=hermite_normal_form(Matrix([[int(Fraction(x)*den) for x in row] for row in C]).T).T
        B=[tuple(Fraction(int(x),den) for x in r) for r in H.tolist()]
    return B
