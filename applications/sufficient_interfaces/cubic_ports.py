"""Acquire hidden quadratic slices of a Boolean cubic, then sum exactly.

Variables, monomials, vectors and dual vectors are bitmasks. A polynomial
is a set of masks with coefficient one (Boolean ANF, not a multiset).
"""
from itertools import combinations

def bits(m):
    while m:
        yield m & -m
        m &= m-1

def all_vectors(basis):
    for i in range(1 << len(basis)):
        x=0
        for b in bits(i):
            x ^= basis[b.bit_length()-1]
        yield x

def parity(x):
    return x.bit_count() & 1

def independent(cols):
    piv={}
    keep=[]
    for c in cols:
        v=c
        while v:
            b=v & -v
            if b not in piv:
                piv[b]=v
                keep.append(c)
                break
            v ^= piv[b]
    return keep

def kernel(B, rows):
    """Ambient basis of simultaneous zero space inside span(B)."""
    B=list(B)
    for r in rows:
        a=next((x for x in B if parity(r&x)),0)
        if a:
            B=[x^a if parity(r&x) else x for x in B if x!=a]
    return B

def polar(f):
    if any(m<0 or m.bit_count()>3 for m in f):
        raise ValueError('degree exceeds three or invalid mask')
    triples=[tuple(bits(m)) for m in f if m.bit_count()==3]
    def row(x,y):
        r=0
        for a,b,c in triples:
            if x&a:
                if y&b:r^=c
                if y&c:r^=b
            if x&b:
                if y&a:r^=c
                if y&c:r^=a
            if x&c:
                if y&a:r^=b
                if y&b:r^=a
        return r
    return row

def restrict_rows(rows,B):
    return [sum(parity(r&b)<<j for j,b in enumerate(B)) for r in rows]

def acquire(f,n,k):
    if not 0<=k<=n or any(m>>n for m in f): raise ValueError('dimension')
    R=polar(f)
    V=[1<<j for j in range(n)]
    blocks=[]
    tests=0
    while True:
        L=[]
        while len(V)-len(L)>k:
            comp=independent(L+V)[len(L):len(L)+k+1]
            for a in all_vectors(comp):
                if not a:continue
                tests+=1
                if len(independent(restrict_rows((R(a,b) for b in V),V)))<=2*k:
                    L.append(a)
                    break
            else:
                return {'lower':k+1,'obstruction':'high_rank',
                        'ambient':V,'complement':comp,'tests':tests}
        # Fill cheap remaining directions; a partial isotropic span may hide
        # additional separated triples that strengthen the lower certificate.
        for a in independent(L+V)[len(L):]:
            tests+=1
            if len(independent(restrict_rows((R(a,b) for b in V),V)))<=2*k:
                L.append(a)
        tri=next(((a,b,c) for a,b,c in combinations(L,3) if parity(R(a,b)&c)),None)
        if tri is None:
            # Also terminate without any loss if the whole current space is isotropic.
            if not any(parity(R(a,b)&c) for a,b,c in combinations(V,3)):L=V
            return {'basis':L,'blocks':blocks,'upper':n-len(L),
                    'lower':len(blocks),'tests':tests}
        blocks.append(tri)
        if len(blocks)>k:
            return {'lower':k+1,'obstruction':'separated_triples','blocks':blocks,'tests':tests}
        V=kernel(V,[R(a,b) for a in tri for b in V])

def verify(f,n,k,out):
    """Check a success or either failure witness without replaying the search."""
    R=polar(f)
    def valid(L):
        return all(0<x<(1<<n) for x in L) and len(independent(L))==len(L)
    if out.get('obstruction')=='high_rank':
        V,C=out['ambient'],out['complement']
        return (valid(V) and valid(C) and len(C)==k+1 and len(independent(V+C))==len(V)
                and all(len(independent(restrict_rows((R(a,b) for b in V),V)))>2*k
                        for a in all_vectors(C) if a) and out['lower']==k+1)
    H=[b for t in out['blocks'] for b in t]
    if not valid(H) or any(parity(R(H[i],H[j])&H[l]) != (i//3==l//3)
                           for i,j,l in combinations(range(len(H)),3)):return False
    if any(len(t)!=3 for t in out['blocks']) or out['lower']!=len(out['blocks']):return False
    if 'obstruction' in out:
        return out['obstruction']=='separated_triples' and out['lower']==k+1
    B=out['basis']
    return (valid(B) and n-len(B)==out['upper']<=6*k*k+k and
            not any(parity(R(a,b)&c) for a,b,c in combinations(B,3)))

def ev(f,x):
    return sum(x&m==m for m in f)&1

def prod(f,g):
    r=set()
    for a in f:
        for b in g:r.symmetric_difference_update({a|b})
    return r

def quadratic_sum(f,n):
    """Exact signed sum via sum_{x,y} (-1)^(xy+xA+yB+C)."""
    if any(m.bit_count()>2 or m>>n for m in f):raise ValueError('not quadratic')
    power=n
    while True:
        pair=next((m for m in f if m.bit_count()==2),None)
        if pair is None:
            if f-{0}:return 0
            return -(1<<power) if 0 in f else 1<<power
        x,y=bits(pair)
        A={m^x for m in f if m&x and not m&y}
        B={m^y for m in f if m&y and not m&x}
        f={m for m in f if not m&pair} ^ prod(A,B)
        power-=1

def signed_sum(f,n,B):
    if len(independent(B))!=len(B) or any(x>>n for x in B) or any(x>>n for x in f):
        raise ValueError('invalid subspace or source')
    R=polar(f)
    if any(parity(R(a,b)&c) for a,b,c in combinations(B,3)):
        raise ValueError('cubic obstruction')
    C=independent(B+[1<<i for i in range(n)])[len(B):]
    total=0
    for t in all_vectors(C):
        c=ev(f,t)
        d=[ev(f,t^a)^c for a in B]
        q=({0} if c else set())|{1<<i for i,x in enumerate(d) if x}
        for i,j in combinations(range(len(B)),2):
            if ev(f,t^B[i]^B[j])^d[i]^d[j]^c:q.add((1<<i)|(1<<j))
        total+=quadratic_sum(q,len(B))
    return total

def verifier_phase(eq,n):
    if any(m.bit_count()>2 or m>>n for q in eq for m in q):raise ValueError()
    return {m|(1<<(n+j)) for j,q in enumerate(eq) for m in q}

def count(eq,n,k):
    f=verifier_phase(eq,n)
    d=n+len(eq)
    out=acquire(f,d,k)
    if not verify(f,d,k,out):raise ArithmeticError('bad certificate')
    if 'obstruction' in out:return None,out
    value,r=divmod(signed_sum(f,d,out['basis']),1<<len(eq))
    if r or not 0<=value<=2**n:raise ArithmeticError('invalid count')
    return value,out
def codimension_spaces(B,r):
    """All codimension r subspaces, as kernels of unique RREF rows in B coordinates."""
    d=len(B)
    for piv in combinations(range(d),r):
        free=[j for j in range(d) if j not in piv]
        slots=[(i,j) for i in piv for j in free if j>i]
        for s in range(1<<len(slots)):
            out={j:B[j] for j in free}
            for a in bits(s):
                i,j=slots[a.bit_length()-1]
                out[j]^=B[i]
            yield list(out.values())

def exact_slice(f,n,k):
    """Iterative compression to optimal threshold k. Exponential in k, not n."""
    if not 0<=k<=n or any(m>>n for m in f):raise ValueError()
    R=polar(f)
    B=[]
    for size in range(1,n+1):
        V=[1<<i for i in range(size)]
        if size<=k:continue
        U=independent(B+V)[len(B):]
        def compress():
            for s in range(k+1):
                r=k-s
                for D in codimension_spaces(U,s):
                    A=B+D
                    rad=kernel(A,[R(a,b) for a,b in combinations(A,2)])
                    G=independent(rad+A)[len(rad):]
                    if len(G)>len(D)+2*r*len(D)+r:continue
                    for P in codimension_spaces(G,min(len(G),r)):
                        if not any(parity(R(a,b)&c) for a,b,c in combinations(P,3)):
                            return (rad+P)[:size-k]
            return None
        B=compress()
        if B is None:return None
    return B

def cnf_system(clauses,n):
    """Signed 1-based literals. The AND chain has a unique extension on each input."""
    nvars=n
    eq=[]
    for clause in clauses:
        b={0}
        for v in clause:
            if not 1<=abs(v)<=n:raise ValueError('literal out of range')
            l={1<<(abs(v)-1)}
            if v>0:l.add(0)
            if b=={0}:
                b=l
            else:
                z={1<<nvars}
                nvars+=1
                eq.append(z^prod(b,l))
                b=z
        eq.append(b)
    return eq,nvars
