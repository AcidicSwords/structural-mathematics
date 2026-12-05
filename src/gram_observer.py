"""Exact source-directed polynomial Gram observer over Z/(p**e).

Promise X=Z.T Z with unrestricted Z in R^(rho x n). A tag represents
one actual pullback g(P.T X P), never a fictitious independent Gram block.
No lifted polynomial space or full word operator is constructed.
"""
from dataclasses import dataclass
from math import isqrt
from operator import index
from sympy import Matrix, ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


def vp(x,p):
    if not x: raise ValueError('valuation of zero')
    k=0
    while x%p==0: x//=p; k+=1
    return k


def modulus(p,e):
    if p<2 or e<1 or any(p%q==0 for q in range(2,isqrt(p)+1)):
        raise ValueError('prime power required')
    return p**e


def mm(A,B,m):
    if not B: return tuple(() for _ in A)
    cols=tuple(zip(*B))
    if any(len(row)!=len(B) for row in A): raise ValueError('matrix shape')
    return tuple(tuple(sum(x*y for x,y in zip(row,col))%m for col in cols) for row in A)


def checked(A,n,m):
    A=tuple(tuple(index(x)%m for x in row) for row in A)
    if len(A)!=n or not A or not A[0] or any(len(r)!=len(A[0]) for r in A):
        raise ValueError('matrix shape')
    return A


@dataclass(frozen=True)
class Detector:
    port: tuple
    terms: tuple  # (integer coefficient, tuple of Gram entry pairs)
    seed: int=0
    word: tuple=()

    @property
    def width(self): return len(self.port[0])
    @property
    def degree(self): return max((len(t) for _,t in self.terms),default=0)

    def pull(self,A,a,m):
        return Detector(mm(A,self.port,m),self.terms,self.seed,(a,)+self.word)

    def evaluate(self,Z,m):
        return evaluate_block(mm(Z,self.port,m),self.terms,m)


def evaluate_block(Y,terms,m):
    g={};ans=0
    for c,mon in terms:
        t=c
        for i,j in mon:
            k=(min(i,j),max(i,j))
            if k not in g: g[k]=sum(row[i]*row[j] for row in Y)%m
            t=t*g[k]%m
        ans=(ans+t)%m
    return ans


def compress(ports,p,e):
    """Invertible row operations put the joint port in its first k rows.
    Return compressed columns and reversible operations; no n-by-n frame.
    """
    m=p**e;n=len(ports[0]);w=[len(P[0]) for P in ports]
    C=[list(x for P in ports for x in P[i]) for i in range(n)]
    ops=[];k=0;unused=set(range(sum(w)))
    while k<n and unused:
        best=min(((vp(C[i][j],p),i,j) for i in range(k,n) for j in unused if C[i][j]),default=None)
        if best is None: break
        a,i,j=best;pa=p**a
        if i!=k:
            C[k],C[i]=C[i],C[k];ops.append(('swap',k,i,0))
        inv=pow(C[k][j]//pa,-1,m//pa)
        for i in range(k+1,n):
            if C[i][j]:
                q=(C[i][j]//pa)*inv%(m//pa)
                C[i]=[(x-q*y)%m for x,y in zip(C[i],C[k])]
                ops.append(('sub',i,k,q))
        unused.remove(j);k+=1
    assert all(not any(row) for row in C[k:])
    out=[];a=0
    for width in w:
        out.append(tuple(tuple(row[a:a+width]) for row in C[:k]));a+=width
    return out,k,ops


def lift(Y,n,ops,m):
    """Given reduced factor rows Y, produce an actual Z with Z P=Y P'."""
    Z=[list(row)+[0]*(n-len(row)) for row in Y]
    # If C'=U C then Z=[Y,0] U. Right-multiply elementary row
    # operations in reverse chronological order.
    for kind,i,j,q in reversed(ops):
        for row in Z:
            if kind=='swap': row[i],row[j]=row[j],row[i]
            else: row[j]=(row[j]-q*row[i])%m
    return tuple(tuple(row) for row in Z)


def grid(n,D,p,e):
    """Exact degree-D polynomial-function test set; factorial-null indices omitted."""
    if n==0:
        yield ();return
    costs=[0]*(D+1)
    for a in range(1,D+1): costs[a]=costs[a-1]+vp(a,p)
    def go(i,budget,valuation,head):
        if i==n:
            yield tuple(head);return
        for a in range(budget+1):
            v=valuation+costs[a]
            if v>=e: break
            head.append(a);yield from go(i+1,budget-a,v,head);head.pop()
    yield from go(0,D,0,[])


class RowSpan:
    """Echelon span over a finite chain ring, including torsion tails."""
    def __init__(self,p,e,n): self.p,self.e,self.m,self.n=p,e,p**e,n;self.piv={}
    def reduce(self,v):
        v=tuple(v)
        for i,(a,row) in sorted(self.piv.items()):
            if v[i]%a: return v
            q=v[i]//a
            if q: v=tuple((x-q*y)%self.m for x,y in zip(v,row))
        return v
    def contains(self,v): return not any(self.reduce(v))
    def add(self,v):
        m=self.m;p=self.p
        if self.contains(v): return False
        todo=[tuple(x%m for x in v)]
        while todo:
            v=todo.pop()
            while any(v):
                i=next(j for j,x in enumerate(v) if x)
                a=p**vp(v[i],p);old=self.piv.get(i)
                if old and a>=old[0]:
                    q=v[i]//old[0];v=tuple((x-q*y)%m for x,y in zip(v,old[1]));continue
                u=pow(v[i]//a,-1,m)
                row=tuple(u*x%m for x in v)
                self.piv[i]=(a,row)
                if old: todo.append(old[1])
                tail=tuple((m//a)*x%m for x in row)
                if any(tail): todo.append(tail)
                break
        return True


def solve(rows,h,m):
    if not rows: return (0,)*h
    if not h: return () if all(not r[-1] for r in rows) else None
    A=Matrix([r[:-1] for r in rows]);y=Matrix([r[-1] for r in rows])
    D,U,W=map(lambda x:x.to_Matrix(),smith_normal_decomp(DomainMatrix.from_Matrix(A).convert_to(ZZ)))
    from math import gcd
    z=U*y;t=[0]*h
    for i in range(A.rows):
        a=int(D[i,i]) if i<h else 0;b=int(z[i])%m
        if not a:
            if b:return None
        else:
            g=gcd(a,m)
            if b%g:return None
            if m//g>1:t[i]=b//g*pow(a//g,-1,m//g)%(m//g)
    return tuple(int(x)%m for x in W*Matrix(t))


def membership(basis,candidate,rho,p,e,stats=None,limit=None):
    """Exact function membership, with actual factor-point obstruction rows.
    The finite grid is in the joint *port* span, not the ambient lift.
    """
    m=p**e;fs=[*basis,candidate];h=len(basis);n=len(candidate.port)
    P,k,ops=compress([f.port for f in fs],p,e)
    D=2*max(f.degree for f in fs);space=RowSpan(p,e,h+1)
    rows=[];points=[];c=(0,)*h;count=0
    for v in grid(rho*k,D,p,e):
        if limit is not None and count>=limit: raise RuntimeError('grid budget exhausted; no certificate')
        Y=tuple(v[i*k:(i+1)*k] for i in range(rho));count+=1
        row=tuple(evaluate_block(mm(Y,Q,m) if k else tuple((0,)*f.width for _ in range(rho)),f.terms,m) for f,Q in zip(fs,P))
        if space.add(row):
            rows.append(row);points.append(v);c=solve(rows,h,m)
            if c is None:break
    if stats is not None:
        stats['checks']+=1;stats['evaluations']+=count;stats['max_variables']=max(stats['max_variables'],rho*k)
        stats['max_test_rows']=max(stats['max_test_rows'],len(rows))
    if c is None:
        witnesses=[lift(tuple(v[i*k:(i+1)*k] for i in range(rho)),n,ops,m) for v in points]
        return None,witnesses
    return c,[]


def validate_source(actions,seeds,rho,p,e):
    m=modulus(p,e)
    if rho<1 or not seeds: raise ValueError('positive factor rank and seeds required')
    n=len(seeds[0].port);actions=[checked(A,n,m) for A in actions]
    if any(len(A[0])!=n for A in actions): raise ValueError('square action required')
    seeds=[Detector(checked(f.port,n,m),tuple((index(c),tuple((index(i),index(j)) for i,j in mon)) for c,mon in f.terms),i) for i,f in enumerate(seeds)]
    if any(not(0<=i<f.width and 0<=j<f.width) for f in seeds for _,mon in f.terms for i,j in mon):raise ValueError('Gram index')
    return m,n,actions,seeds


def compile_observer(actions,seeds,rho,p,e,limit=None):
    """Returns actual functions, exact induced linear transitions and seed decoders."""
    m,n,actions,seeds=validate_source(actions,seeds,rho,p,e)
    B=[];stats=dict(checks=0,evaluations=0,max_variables=0,max_test_rows=0,source_pulls=0)
    def admit(f):
        c,w=membership(B,f,rho,p,e,stats,limit)
        if c is None:B.append(f);return True
        return False
    for f in seeds:admit(f)
    i=0
    while i<len(B):
        for a,A in enumerate(actions):
            stats['source_pulls']+=1;admit(B[i].pull(A,a,m))
        i+=1
    stats['accepted']=len(B)
    # Irredundant generating list is minimal over the finite local ring.
    i=0
    while i<len(B):
        if membership(B[:i]+B[i+1:],B[i],rho,p,e,stats,limit)[0] is not None:B.pop(i)
        else:i+=1
    outputs=[membership(B,f,rho,p,e,stats,limit)[0] for f in seeds]
    transitions=[[membership(B,f.pull(A,a,m),rho,p,e,stats,limit)[0] for f in B] for a,A in enumerate(actions)]
    assert all(c is not None for c in outputs) and all(c is not None for T in transitions for c in T)
    return B,outputs,transitions,stats


def apply_rows(T,q,m):return tuple(sum(a*b for a,b in zip(row,q))%m for row in T)


def verify_observer(actions,seeds,rho,p,e,B,outputs,transitions,limit=None):
    """Replays provenance and proposed relations by exact grid evaluation.
    Does not trust acquisition choices or require minimum cardinality.
    """
    m,n,actions,seeds=validate_source(actions,seeds,rho,p,e)
    def same_relation(f,c):
        if c is None or len(c)!=len(B):return False
        try: c=tuple(index(x)%m for x in c)
        except TypeError:return False
        fs=[*B,f];P,k,_=compress([g.port for g in fs],p,e)
        D=2*max(g.degree for g in fs)
        for count,v in enumerate(grid(rho*k,D,p,e)):
            if limit is not None and count>=limit:raise RuntimeError('replay budget exhausted')
            Y=tuple(v[i*k:(i+1)*k] for i in range(rho))
            row=[evaluate_block(mm(Y,Q,m) if k else tuple((0,)*g.width for _ in range(rho)),g.terms,m) for g,Q in zip(fs,P)]
            if (sum(a*b for a,b in zip(c,row))-row[-1])%m:return False
        return True
    for f in B:
        if not 0<=f.seed<len(seeds):return False
        s=seeds[f.seed];P=s.port
        for a in reversed(f.word):
            if not 0<=a<len(actions):return False
            P=mm(actions[a],P,m)
        if P!=f.port or s.terms!=f.terms:return False
    if len(outputs)!=len(seeds) or len(transitions)!=len(actions):return False
    return all(same_relation(f,c) for f,c in zip(seeds,outputs)) and all(len(T)==len(B) and all(same_relation(f.pull(A,a,m),c) for f,c in zip(B,T)) for a,(A,T) in enumerate(zip(actions,transitions)))


def factorial_order(n,p):
    v=0
    while n:
        n//=p;v+=n
    return v


def semantic_breaker(basis,candidate,rho,p,e,limit=None):
    """Exact semantic (not merely linear) dependency of a candidate.

    Return two actual factors with equal basis code and different candidate,
    or None. Uses the raised-precision polynomial mask theorem, or the
    smaller complete reduced factor-pair domain. No decoding table acquired.
    """
    from itertools import product
    from math import comb
    m=modulus(p,e);fs=[*basis,candidate];n=len(candidate.port)
    P,k,ops=compress([f.port for f in fs],p,e)
    z=rho*k;D=2*(candidate.degree+e*(m-1)*sum(f.degree for f in basis))
    E=e+e*len(basis)*factorial_order(m-1,p)
    if m**(2*z)<=comb(2*z+D,D):nodes=product(range(m),repeat=2*z)
    else:nodes=grid(2*z,D,p,E)
    def ev(v):
        Y=tuple(v[i*k:(i+1)*k] for i in range(rho))
        vals=tuple(evaluate_block(mm(Y,Q,m) if k else tuple((0,)*f.width for _ in range(rho)),f.terms,m) for f,Q in zip(fs,P))
        return Y,vals
    for count,v in enumerate(nodes):
        if limit is not None and count>=limit:raise RuntimeError('semantic budget exhausted; no certificate')
        Y,u=ev(v[:z]);W,w=ev(v[z:])
        if u[:-1]==w[:-1] and u[-1]!=w[-1]:return lift(Y,n,ops,m),lift(W,n,ops,m)
    return None


def verify_polynomial_decoder(basis,candidate,decoder,rho,p,e,limit=None):
    """Check candidate=polynomial(basis) on the actual Gram promise.
    decoder terms are (integer coefficient, tuple of code indices).
    No expanded polynomial of the original factor variables is constructed.
    """
    m=modulus(p,e);fs=[*basis,candidate];n=len(candidate.port)
    terms=tuple((index(c),tuple(index(i) for i in mon)) for c,mon in decoder)
    if any(not 0<=i<len(basis) for _,mon in terms for i in mon):raise ValueError('decoder index')
    P,k,_=compress([f.port for f in fs],p,e)
    D=2*max(candidate.degree,max((sum(basis[i].degree for i in mon) for _,mon in terms),default=0))
    for count,v in enumerate(grid(rho*k,D,p,e)):
        if limit is not None and count>=limit:raise RuntimeError('decoder budget exhausted; no certificate')
        Y=tuple(v[i*k:(i+1)*k] for i in range(rho))
        vals=tuple(evaluate_block(mm(Y,Q,m) if k else tuple((0,)*f.width for _ in range(rho)),f.terms,m) for f,Q in zip(fs,P))
        value=0
        for c,mon in terms:
            t=c
            for i in mon:t=t*vals[i]%m
            value=(value+t)%m
        if value!=vals[-1]:return False
    return True


def decoder_degree_bound(h,p,e):
    m=modulus(p,e)
    if h<0:raise ValueError('negative code dimension')
    return min(h*(m-1),h*(p-1)+p*(e-1))


def evaluate_newton_decoder(decoder,code,m):
    ans=0
    for c,alpha in decoder:
        t=c
        for x,a in zip(code,alpha):
            for j in range(a):t=t*(x-j)%m
        ans=(ans+t)%m
    return ans


def synthesize_decoder(basis,candidate,rho,p,e,max_degree,limit=None,max_terms=None):
    """Exact bounded-degree Newton decoder, without an ambient polynomial lift.

    None means no decoder at this degree; if the degree reaches the universal
    bound it means no polynomial decoder over R at all. A resource cap raises.
    Negative witnesses are actual factor points with inconsistent equations.
    """
    m=modulus(p,e);h=len(basis);fs=[*basis,candidate];n=len(candidate.port)
    if max_degree<0:raise ValueError('negative degree')
    indices=[]
    for alpha in grid(h,min(max_degree,decoder_degree_bound(h,p,e)),p,e):
        if max_terms is not None and len(indices)>=max_terms:raise RuntimeError('decoder term budget exhausted')
        indices.append(alpha)
    P,k,ops=compress([f.port for f in fs],p,e)
    D=2*max(candidate.degree,max(sum(a*f.degree for a,f in zip(alpha,basis)) for alpha in indices))
    space=RowSpan(p,e,len(indices)+1);rows=[];points=[];c=(0,)*len(indices)
    for count,v in enumerate(grid(rho*k,D,p,e)):
        if limit is not None and count>=limit:raise RuntimeError('decoder grid budget exhausted')
        Y=tuple(v[i*k:(i+1)*k] for i in range(rho))
        vals=tuple(evaluate_block(mm(Y,Q,m) if k else tuple((0,)*f.width for _ in range(rho)),f.terms,m) for f,Q in zip(fs,P))
        row=tuple(evaluate_newton_decoder(((1,alpha),),vals[:-1],m) for alpha in indices)+(vals[-1],)
        if space.add(row):
            rows.append(row);points.append(v);c=solve(rows,len(indices),m)
            if c is None:break
    if c is None:
        return None,[lift(tuple(v[i*k:(i+1)*k] for i in range(rho)),n,ops,m) for v in points]
    return [(a,alpha) for a,alpha in zip(c,indices) if a],[]


def verify_newton_decoder(basis,candidate,decoder,rho,p,e,limit=None):
    m=modulus(p,e);fs=[*basis,candidate]
    decoder=[(index(c),tuple(index(a) for a in alpha)) for c,alpha in decoder]
    if any(len(alpha)!=len(basis) or any(a<0 for a in alpha) for _,alpha in decoder):raise ValueError('decoder exponents')
    P,k,_=compress([f.port for f in fs],p,e)
    D=2*max(candidate.degree,max((sum(a*f.degree for a,f in zip(alpha,basis)) for _,alpha in decoder),default=0))
    for count,v in enumerate(grid(rho*k,D,p,e)):
        if limit is not None and count>=limit:raise RuntimeError('decoder replay budget exhausted')
        Y=tuple(v[i*k:(i+1)*k] for i in range(rho))
        vals=tuple(evaluate_block(mm(Y,Q,m) if k else tuple((0,)*f.width for _ in range(rho)),f.terms,m) for f,Q in zip(fs,P))
        if evaluate_newton_decoder(decoder,vals[:-1],m)!=vals[-1]:return False
    return True
