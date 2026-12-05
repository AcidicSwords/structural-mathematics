"""Two-root residual core elimination for the joint Mobius chart.

Polynomials are tuples in y with coefficients in Z[x]. Each coordinate is
(constant, value) or (root index 0/1, Mobius matrix). All selected arithmetic
incidences survive as exact polynomial constraints. Resultants restrict root
coordinates without enumerating their numerical universe. Degenerate fibers
are resolved by actual first entry, not by assuming a nonzero denominator.
"""
from functools import lru_cache
from itertools import combinations
from fork_equations import poly,add as padd,mul as pmul,ev,roots
from joint_core import at,inv,values
from implicit_boundary import closure
from return_tree import eval_op

Z=(0,);O=(1,)


def trim(p):
    q=list(p)
    while len(q)>1 and q[-1]==Z:q.pop()
    return tuple(q) if q else (Z,)


def add(p,q,s=1):
    a=list(p)+[Z]*max(0,len(q)-len(p))
    for i,v in enumerate(q):a[i]=padd(a[i],v,s)
    return trim(a)


def mul(p,q):
    a=[Z]*(len(p)+len(q)-1)
    for i,u in enumerate(p):
        for j,v in enumerate(q):a[i+j]=padd(a[i+j],pmul(u,v))
    return trim(a)


def prod(*ps):
    p=(O,)
    for q in ps:p=mul(p,q)
    return p


def forms(v):
    i,f=v
    if i is None:return ((f,),),(O,)
    a,b,c,d=f
    if i==0:return (poly((b,a)),),(poly((d,c)),)
    if i==1:return trim(((b,),(a,))),trim(((d,),(c,)))
    raise ValueError('two-root system only')


def equation(op,a,b,c):
    n,d=forms(a);u,v=forms(b);p,q=forms(c)
    if op=='+':return add(add(prod(n,v,q),prod(u,d,q)),prod(p,d,v),-1)
    if op=='-':return add(add(prod(n,v,q),prod(u,d,q),-1),prod(p,d,v),-1)
    if op=='*':return add(prod(n,u,q),prod(p,d,v),-1)
    if op=='/':return add(prod(n,v,q),prod(p,u,d),-1)
    raise ValueError('unknown operation')


def resultant(p,q):
    """Sylvester determinant over Z[x], via signed subset expansion.

    The only production use has y degree <=3; determinant order <=6.
    No field division, rank assumption or floating point is involved.
    """
    m,n=len(p)-1,len(q)-1
    if m<1 or n<1:raise ValueError('positive y degrees required')
    k=m+n;matrix=[]
    for f,rows in ((p,n),(q,m)):
        for i in range(rows):matrix.append([Z]*i+list(reversed(f))+[Z]*(k-i-len(f)))
    @lru_cache(None)
    def det(mask):
        if not mask:return O
        row=k-mask.bit_count();s=1;out=Z
        for j in range(k):
            if mask>>j&1:
                if matrix[row][j]!=Z:out=padd(out,pmul(matrix[row][j],det(mask^(1<<j))),s)
                s=-s
        return out
    return det((1<<k)-1)


def transpose(p):
    """Exchange the two root coordinates."""
    return trim(tuple(poly(c[i] if i<len(c) else 0 for c in p) for i in range(max(map(len,p)))))


def common_roots(ps,L):
    ps=[poly(p) for p in ps];ps=[p for p in ps if p!=Z]
    if not ps:return None
    p=min(ps,key=len);R=roots(p,1,L)
    assert R is not None
    return tuple(x for x in R if all(ev(q,x)==0 for q in ps))


def projection(ps,L):
    """Necessary finite x domain, or None when projection is unconstrained here.

    Degree drops and common components cannot cause false exclusion: a
    common finite y-root makes the Sylvester determinant zero even after
    specialization. A zero resultant makes no exclusion whatsoever.
    """
    one=[p[0] for p in ps if len(p)==1 and p[0]!=Z]
    pairs=0
    for p,q in combinations([p for p in ps if len(p)>1],2):
        pairs+=1;r=resultant(p,q)
        if r!=Z:one.append(r)
    return common_roots(one,L),dict(resultants=pairs,nonzero=len(one),max_degree=max((len(p)-1 for p in one),default=0))


def specialize(ps,x,L):
    return common_roots([poly(ev(c,x) for c in p) for p in ps],L)


def decode(v,x,y,L):
    i,f=v
    return f if i is None else at(f,(x,y)[i],L)


def solve(B,T,L,C,D,relations):
    """All entry-attainable placements satisfying supplied joint incidences.

    Inputs C,D contain all helper maps, including the identity root. The
    equations are tuples (op, left, right, out). Fixed coordinates must
    belong to B or T. Result is a dictionary with actual rooted derivation,
    not a claim that selected incidence recipes occur in that order.
    """
    B=set(B);T=set(T)-B;K=B|T
    if not B or any(not 1<=v<=L for v in K):raise ValueError('invalid base')
    for op,*args in relations:
        for i,f in args:
            if i is None:
                if f not in K:raise ValueError('unbound constant')
            elif i not in (0,1) or f not in (C,D)[i]:raise ValueError('unbound map')
    ps=[equation(*r) for r in relations]
    X,sx=projection(ps,L);Y,sy=projection([transpose(p) for p in ps],L)
    stats=dict(x=sx,y=sy,root_pairs=0,entry_roots=0,finite_x=None if X is None else len(X),finite_y=None if Y is None else len(Y))
    if X==() or Y==():return {},stats
    def entry(H,M):
        live,_,boundary=closure(B,T,H,L);out=set()
        for f in M:
            ff=inv(f)
            for v in boundary:
                x=at(ff,v,L)
                if x is not None:out.add(x)
        stats['entry_roots']+=len(out);return out
    # Prefer a finite projection. When neither resultant forces a finite
    # domain, actual chronology chooses which component enters first.
    if X is not None and (Y is None or len(X)<=len(Y)):jobs=[(0,X)]
    elif Y is not None:jobs=[(1,Y)]
    else:jobs=[(0,entry(set(),C)),(1,entry(set(),D))]
    ans={};seen=set()
    for i,first in jobs:
        M,N=(C,D) if i==0 else (D,C)
        Q=ps if i==0 else [transpose(p) for p in ps]
        for x in first:
            H=values(M,x,L)
            if H is None or H&K:continue
            tail=specialize(Q,x,L)
            if tail is None:tail=entry(H,N)
            for y in tail:
                W=values(N,y,L)
                if W is None or W&(K|H):continue
                u,v=(x,y) if i==0 else (y,x)
                if (u,v) in seen:continue
                seen.add((u,v));stats['root_pairs']+=1
                ok=True
                for op,a,b,c in relations:
                    aa,bb,cc=(decode(z,u,v,L) for z in (a,b,c))
                    if aa is None or bb is None or cc is None or eval_op(op,aa,bb,L)!=cc:ok=False;break
                if not ok:continue
                live,g,_=closure(B,T,H|W,L)
                if T|H|W<=live:ans[(u,v)]=g
    return ans,stats
