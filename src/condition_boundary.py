"""CR.11-14: exact dual boundary tests over Z/(p^e).

Column states, row detectors. A probe (x,f) returns f T x. Modular
Hermite lattices and Smith coordinates are exact; no full operator orbit.
The general probe chart may itself require d^2 coordinates. Costs count
oracle returns, not HNF/SNF arithmetic or source validation.
"""
from dataclasses import dataclass
from math import gcd, isqrt
from operator import index
from sympy import Matrix, eye, ZZ
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


def vec(x,n,m):
    x=tuple(index(a)%m for a in x)
    if len(x)!=n: raise ValueError('vector dimension')
    return x


def dot(x,y,m):
    if len(x)!=len(y): raise ValueError('pairing dimension')
    return sum(a*b for a,b in zip(x,y))%m


def matvec(T,x,m):
    return tuple(dot(row,x,m) for row in T)


def unit(n,i): return tuple(int(j==i) for j in range(n))


class Module:
    def __init__(self,n,m,generators=()):
        if n<1 or m<2: raise ValueError('invalid carrier')
        self.n,self.m=n,m
        g=[Matrix(vec(v,n,m)) for v in generators]
        self.H=hermite_normal_form(Matrix.hstack(m*eye(n),*g))
        self.I=self.H.inv()

    @property
    def generators(self):
        return [v for j in range(self.n) if any(v:=vec(self.H[:,j],self.n,self.m))]

    @property
    def size(self): return self.m**self.n//abs(int(self.H.det()))

    def contains(self,v):
        return all(z.q==1 for z in self.I*Matrix(vec(v,self.n,self.m)))

    def includes(self,Q):
        if (self.n,self.m)!=(Q.n,Q.m): raise ValueError('carrier mismatch')
        return all(self.contains(v) for v in Q.generators)

    def extend(self,vs): return Module(self.n,self.m,[*self.generators,*vs])

    def annihilator(self):
        # Row generators for {f: f H = 0 mod m}.
        return [v for row in (self.m*self.I).tolist() if any(v:=vec(row,self.n,self.m))]

    def separator(self,v):
        return next((f for f in self.annihilator() if dot(f,v,self.m)),None)


def scale(a,x,m): return tuple(a*t%m for t in x)


def prime_power(p,e):
    if p<2 or e<1 or any(p%q==0 for q in range(2,isqrt(p)+1)):
        raise ValueError('prime power required')
    return p**e


def normalized(M,p,e):
    if M.m!=prime_power(p,e): raise ValueError('wrong modulus')
    b=next(t for t in range(e+1) if all(M.contains(scale(p**t,unit(M.n,i),M.m)) for i in range(M.n)))
    return Module(M.n,M.m,[scale(p**(e-b),x,M.m) for x in M.generators]),b


@dataclass(frozen=True)
class Probe:
    x: tuple
    f: tuple

    def coefficients(self,m):
        return tuple(a*b%m for a in self.f for b in self.x)


def boundary(M):
    return [Probe(x,f) for x in M.generators for f in M.annihilator()]


def prior_chart(d,m,modules=(),queried=()):
    probes=[]
    for M in modules:
        if (M.n,M.m)!=(d,m): raise ValueError('carrier mismatch')
        probes.extend(boundary(M))
    probes.extend(Probe(vec(x,d,m),unit(d,i)) for x in queried for i in range(d))
    return Module(d*d,m,[z.coefficients(m) for z in probes])


def minimum_extension(C, candidates, p):
    """Return a minimum sublist of candidates generating the extension over C.
    Select a basis modulo p of (C+span candidates)/C, then apply Nakayama.
    """
    if p<2 or any(p%q==0 for q in range(2,isqrt(p)+1)):
        raise ValueError('prime required')
    q=C.m
    while q%p==0: q//=p
    if q!=1: raise ValueError('modulus not a power of p')
    candidates=[vec(x,C.n,C.m) for x in candidates]
    J=C.extend(candidates)
    P=C.extend([scale(p,x,C.m) for x in J.generators])
    initial=P.size
    selected=[]
    for i,x in enumerate(candidates):
        if not P.contains(x):
            selected.append(i); P=P.extend([x])
    assert P.includes(J) and J.size==initial*p**len(selected)
    assert C.extend([candidates[i] for i in selected]).includes(J)
    return selected


def plan(M,C,p):
    if (C.n,C.m)!=(M.n**2,M.m): raise ValueError('probe carrier mismatch')
    P=boundary(M)
    selected=minimum_extension(C,[z.coefficients(M.m) for z in P],p)
    return [P[i] for i in selected]


def breaker(M,C):
    """A homogeneous operator difference respecting prior probe constraints.
    It violates candidate M iff its boundary is not contained in C.
    """
    if (C.n,C.m)!=(M.n**2,M.m): raise ValueError('probe carrier mismatch')
    for q in boundary(M):
        f=C.separator(q.coefficients(M.m))
        if f is not None:
            d=M.n
            T=tuple(f[i*d:(i+1)*d] for i in range(d))
            assert not M.contains(matvec(T,q.x,M.m))
            return T,q
    return None


def solve_mod(A,y,m):
    """One solution to A x=y modulo m, or None; exact Smith transforms."""
    A=Matrix(A);y=Matrix(y)
    if y.shape!=(A.rows,1): raise ValueError('linear system dimension')
    if not A.cols: return () if all(int(z)%m==0 for z in y) else None
    D,U,W=map(lambda X:X.to_Matrix(),smith_normal_decomp(DomainMatrix.from_Matrix(A).convert_to(ZZ)))
    z=U*y; t=[0]*A.cols
    for i in range(A.rows):
        a=int(D[i,i]) if i<A.cols else 0
        b=int(z[i])%m
        if a==0:
            if b: return None
        else:
            g=gcd(a,m)
            if b%g: return None
            q=m//g
            if q>1: t[i]=(b//g)*pow(a//g,-1,q)%q
    x=vec(W*Matrix(t),A.cols,m)
    assert vec(A*Matrix(x),A.rows,m)==vec(y,A.rows,m)
    return x


class Transcript:
    """Known linear scalar evaluations, with exact source-consistency replay."""
    def __init__(self,n,m,records=()):
        self.n,self.m=n,m
        self.inputs=[]; self.values=[]
        for x,y in records: self.record(x,y)

    def record(self,x,y):
        x=vec(x,self.n,self.m); y=index(y)%self.m
        new=self.module.extend([x])
        order=new.size//self.module.size
        # Exactly the scalar relation needed for a well-defined extension:
        # the class x+C has order `order`. No full operator is recovered.
        if self.evaluate(scale(order,x,self.m))!=order*y%self.m:
            raise ValueError('inconsistent probe return')
        if order>1:
            self.inputs.append(x);self.values.append(y)
            self.module=new
        return order

    @property
    def module(self):
        if not hasattr(self,'_module'): self._module=Module(self.n,self.m)
        return self._module

    @module.setter
    def module(self,M): self._module=M

    def evaluate(self,x):
        if not self.inputs:
            if any(vec(x,self.n,self.m)): raise ValueError('unknown probe')
            return 0
        c=solve_mod(Matrix(self.inputs).T,vec(x,self.n,self.m),self.m)
        if c is None: raise ValueError('unknown probe')
        return dot(c,self.values,self.m)

    def completion(self):
        if not self.inputs: return (0,)*self.n
        z=solve_mod(self.inputs,self.values,self.m)
        if z is None: raise ValueError('inconsistent transcript')
        return z


def leakage_lifts(M, transcript):
    """One representative of T x + M for each actual module generator x.
    The dual tests determine the coset; no d-by-d operator completion.
    """
    fs=M.annihilator()
    out=[]
    for x in M.generators:
        if fs:
            y=solve_mod(fs,[transcript.evaluate(Probe(x,f).coefficients(M.m)) for f in fs],M.m)
            if y is None: raise ValueError('inconsistent leakage values')
        else:
            y=(0,)*M.n
        out.append((x,y))
    return out


def acquire(seed, oracles, p,e, known=None):
    """Acquire the least invariant module via scalar boundary returns.

    oracles[a](x,f) returns f T_a x, for an actual fixed R-linear T_a.
    known[a] contains sound prior (probe coefficient vector,value) records.
    These are a premise, not automatically verified against hidden T_a.
    Every next module is obtained from exact leakage cosets. Their lifted
    representatives need not be actual vectors returned by the source.
    """
    m=prime_power(p,e)
    if seed.m!=m: raise ValueError('wrong seed modulus')
    d=seed.n;oracles=list(oracles)
    known=[[] for _ in oracles] if known is None else list(known)
    if len(known)!=len(oracles): raise ValueError('prior transcript count')
    Q=[Transcript(d*d,m,records) for records in known]
    M=seed;counts=[0]*len(oracles);digits=[0]*len(oracles);sizes=[M.size];steps=[]
    initial=[t.module.size for t in Q]
    while True:
        emitted=[];receipt=[]
        for a,(oracle,transcript) in enumerate(zip(oracles,Q)):
            queries=plan(M,transcript.module,p)
            observed=[]
            for q in queries:
                answer=oracle(q.x,q.f)
                order=transcript.record(q.coefficients(m),answer)
                while order>1:
                    assert order%p==0
                    order//=p;digits[a]+=1
                counts[a]+=1
                observed.append((q,answer))
            assert breaker(M,transcript.module) is None
            lifts=leakage_lifts(M,transcript)
            emitted.extend(y for x,y in lifts)
            receipt.append((observed,lifts))
        N=M.extend(emitted);steps.append(receipt)
        if N.size==M.size:
            assert all(t.module.size==n*p**k for t,n,k in zip(Q,initial,digits))
            return M,{'queries':counts,'digits':digits,'sizes':sizes,'steps':steps,'transcripts':Q}
        M=N;sizes.append(M.size)


def replay(seed, oracles, p,e, steps, known=None):
    """Independent receipt check, conditional on sound prior probe records.

    Replays only named scalar source returns and the linear consequence
    constraints. No hidden matrix, full operator reconstruction or trust in
    the discovery choices is required. Returns the certified closure.
    """
    m=prime_power(p,e);d=seed.n;oracles=list(oracles);steps=list(steps)
    known=[[] for _ in oracles] if known is None else list(known)
    if seed.m!=m or len(known)!=len(oracles) or not steps:
        raise ValueError('bad receipt carrier')
    Q=[Transcript(d*d,m,records) for records in known]
    M=seed
    for k,step in enumerate(steps):
        if len(step)!=len(Q): raise ValueError('bad stage arity')
        emitted=[];xs=M.generators;fs=M.annihilator()
        for oracle,transcript,(observed,lifts) in zip(oracles,Q,step):
            for q,y in observed:
                if not M.contains(q.x) or any(dot(q.f,x,m) for x in xs):
                    raise ValueError('probe outside boundary')
                if oracle(q.x,q.f)%m!=index(y)%m:
                    raise ValueError('wrong source return')
                transcript.record(q.coefficients(m),y)
            if not all(transcript.module.contains(q.coefficients(m)) for q in boundary(M)):
                raise ValueError('incomplete boundary')
            if [x for x,_ in lifts]!=xs: raise ValueError('missing generator lift')
            for x,y in lifts:
                y=vec(y,d,m)
                if any(dot(f,y,m)!=transcript.evaluate(Probe(x,f).coefficients(m)) for f in fs):
                    raise ValueError('incorrect coset lift')
                emitted.append(y)
        N=M.extend(emitted)
        if N.size==M.size:
            if k!=len(steps)-1: raise ValueError('trailing stages')
            return M
        M=N
    raise ValueError('receipt ended before closure')
