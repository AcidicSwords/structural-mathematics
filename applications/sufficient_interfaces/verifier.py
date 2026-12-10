"""Binary row operations, hidden signed multipartite acquisition, exact counting.
Bits 0..n-1 linear, bit n constant, then lexicographic pair bits.
"""
from itertools import combinations
from functools import reduce
from operator import xor
from random import Random
from functools import cache

def total(xs): return reduce(xor, xs, 0)
def bits(w):
    while w:
        a=w&-w
        yield a.bit_length()-1
        w^=a
def dot(u,v): return (u&v).bit_count()&1
def units(n): return [1<<i for i in range(n)]
def red(d,x):
    for j in sorted(d,reverse=True):
        if (x>>j)&1: x^=d[j]
    return x
def basis(xs):
    d={}
    for x in xs:
        while x:
            j=x.bit_length()-1
            if j not in d:
                d[j]=x
                break
            x^=d[j]
    return d
def null(rows,n):
    d=basis(rows)
    out=[]
    for i in range(n):
        if i in d: continue
        x=1<<i
        for j in sorted(d):
            if dot(d[j],x): x|=1<<j
        out.append(x)
    return out
def act(A,x): return total(A[i] for i in bits(x))
def dual(B):
    # vectors pairing to the standard basis under dot product
    n=len(B)
    if len(basis(B))!=n: raise ValueError("bad basis")
    return [null(B[:i]+B[i+1:],n)[0] for i in range(n)]
def joint(mats,n):
    spaces=[units(n)]
    for A in mats:
        groups=[]
        for V in spaces:
            for b in [0,1]:
                rows=[0]*n
                for j,v in enumerate(V):
                    for i in bits(act(A,v)^(b*v)): rows[i]|=1<<j
                E=[act(V,x) for x in null(rows,len(V))]
                if E: groups.append(E)
        if sum(map(len,groups))!=n: raise ValueError("no simultaneous splitting")
        spaces=groups
    return spaces
@cache
def prs(n): return list(combinations(range(n),2))
def wedge(x,y,n):
    return sum(1<<k for k,(i,j) in enumerate(prs(n))
               if ((x>>i)&(y>>j)^(y>>i)&(x>>j))&1)
def mul(x,y,n): return (wedge(x,y,n)<<(n+1))^(x&y)
def evaluate(f,x,n):
    return dot(f,x|(1<<n)|(sum(1<<k for k,(i,j) in enumerate(prs(n))
                 if (x>>i)&(x>>j)&1)<<(n+1)))
def frame(U,n):
    # Vectors of End(X) occupy bit i+n*j for matrix entry i,j.
    pp=prs(n)
    K=null(U,len(pp))
    def equations():
        for u in U:
            rows=[0]*n
            for l in bits(u):
                i,j=pp[l]
                rows[i]|=1<<j
                rows[j]|=1<<i
            effects=[(rows[a]<<(n*b))^(rows[b]<<(n*a)) for a,b in pp]
            for k in K: yield act(effects,k)
    eq=list(basis(equations()).values())
    D=null(eq,n*n)
    def center():
        yield from eq
        for A in D:
            for i in range(n):
                for j in range(n):
                    row=0
                    for k in range(n):
                        if (A>>(k+n*j))&1: row^=1<<(i+n*k)
                        if (A>>(i+n*k))&1: row^=1<<(k+n*j)
                    yield row
    Z=null(center(),n*n)
    mats=[[(z>>(n*i))&((1<<n)-1) for i in range(n)] for z in Z]
    spaces=joint(mats,n)
    if len(spaces)<2 or min(map(len,spaces))<2: raise ValueError("block sizes")
    return spaces,len(D),len(Z)
def signed(Q,n):
    """None denotes certificate unavailable, never an UNSAT result."""
    try: return _signed(Q,n)
    except ValueError: return None
def _signed(Q,n):
    ds=basis(Q)
    if not ds or min(ds)<=n: raise ValueError("affine row")
    U=[f>>(n+1) for f in ds.values()]
    spaces,dimD,dimZ=frame(U,n)
    if len(U)!=sum(len(X)*len(Y) for X,Y in combinations(spaces,2)):
        raise ValueError("wrong polar dimension")
    primals=sum(spaces,[])
    B=dual(primals)
    groups=[]
    def affine(x,y):
        r=red(ds,mul(x,y,n))
        if r>>(n+1): raise ValueError("polar lift failed")
        return r
    k=0
    for X in spaces:
        end=k+len(X)
        A=B[k:end]
        mats=[]
        for v in B[:k]+B[end:]:
            mats.append([sum(dot(affine(u,v),p)<<j for j,p in enumerate(X))
                         for u in A])
        groups.append([act(A,w) for E in joint(mats,len(X)) for w in E])
        k=end
    B=sum(groups,[])
    P=dual(B)
    labels=[i for i,G in enumerate(groups) for _ in G]
    edges=[]
    recovered=[]
    for i,j in prs(n):
        if labels[i]==labels[j]: continue
        u,v=B[i],B[j]
        r=affine(u,v)
        a,b=dot(P[j],r),dot(P[i],r)
        if r != (b*u ^ a*v ^ ((a*b)<<n)): raise ValueError("sign mismatch")
        edges.append((i,j,1^a,1^b)) # forbidden bit pair
        recovered.append(mul(u,v,n)^r)
    assert len(basis(recovered))==len(ds) and all(red(ds,x)==0 for x in recovered)
    return B,labels,edges,dimD,dimZ

def count(n,edges):
    """Leaf = (assigned coordinates, their values). Contradiction gives no cube."""
    leaves=[]
    stats=dict(internal=0, terminal=0, debit=0)
    def solve(E,M,V):
        if not E:
            leaves.append((M,V))
            stats['terminal']+=1
            return
        x=E[0][0]
        stats['internal']+=1
        sizes=[]
        for t in [0,1]:
            m=M|1<<x
            v=V|t<<x
            F=E
            ok=True
            while True:
                G=[]
                for i,j,a,b in F:
                    if (m>>i)&1:
                        if (v>>i)&1!=a: continue
                        if (m>>j)&1:
                            if (v>>j)&1==b: ok=False
                        else: m|=1<<j; v|=(1-b)<<j
                    elif (m>>j)&1:
                        if (v>>j)&1!=b: continue
                        m|=1<<i; v|=(1-a)<<i
                    else: G.append((i,j,a,b))
                if not ok or len(G)==len(F): break
                F=G
            sizes.append(len(G) if ok else 0)
            if ok: solve(G,m,v)
            else: stats['terminal']+=1
        debit=len(E)-sum(sizes)
        assert debit>=sum(i==x or j==x for i,j,_,_ in E)>0
        stats['debit']+=debit
    solve(edges,0,0)
    assert stats['internal']+1==stats['terminal']<=len(edges)+1
    assert stats['debit']==len(edges)
    return sum(1<<(n-m.bit_count()) for m,_ in leaves),leaves,stats

def mix(L,rng):
    L=L[:]
    for _ in range(8*len(L)):
        i,j=rng.sample(range(len(L)),2)
        L[i]^=L[j]
    return L

def source(sizes,seed,mode='signed'):
    n=sum(sizes)
    rng=Random(seed)
    B=mix(units(n),rng)
    labels=[i for i,t in enumerate(sizes) for _ in range(t)]
    shifts=[rng.randrange(2) for _ in range(n)]
    Q=[]
    for i,j in prs(n):
        if labels[i]==labels[j]: continue
        a,b=shifts[i],shifts[j]
        if mode=='signed': a^=rng.randrange(2); b^=rng.randrange(2)
        Q.append(mul(B[i],B[j],n)^b*B[i]^a*B[j]^((a*b)<<n))
    if mode=='broken': Q[0]^=1<<n
    return mix(Q,rng)
