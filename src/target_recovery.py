"""JP.06-08: target-only recovery on occurrence weight probes.
Field routines assume a prime p. Candidate discovery is not an identity
certificate; the independent exact Boolean-grid replay is exponential in
occurrences. The rational cone reference enumerates convex supports.
"""
from itertools import combinations, product
from math import prod
from fractions import Fraction
from operator import index


def target_value(n, occurrence, z, p):
    occurrence=tuple(occurrence); z=tuple(z)
    if n<0 or p<2 or len(z)!=len(occurrence) or any(not 0<=v<n for v in occurrence):
        raise ValueError('invalid source')
    u=[1]*n
    for v,w in zip(occurrence,z):u[v]=u[v]*index(w)%p
    return prod((1+x)%p for x in u)%p


def calibrate(n, occurrence, q, p, measure, points):
    """Return a candidate decoder or an exact signed source-family breaker.
    measure(z) returns the q actual jet measurements of the product probe.
    A consistent finite transcript alone never certifies a candidate.
    """
    occurrence=tuple(occurrence);piv={};samples=[]
    if q<0:raise ValueError('measurement dimension')
    for z in points:
        z=tuple(index(v)%p for v in z)
        y=target_value(n,occurrence,z,p)
        x=[index(t)%p for t in measure(z)]
        if len(x)!=q:raise ValueError('measurement dimension')
        j=len(samples);samples.append(z);tag={j:1}
        for k,(row,b,h) in sorted(piv.items()):
            a=x[k]
            if a:
                x=[(u-a*v)%p for u,v in zip(x,row)];y=(y-a*b)%p
                for i,c in h.items():tag[i]=(tag.get(i,0)-a*c)%p
        if not any(x):
            if y:
                return {'status':'inconsistent','breaker':[(samples[i],v) for i,v in tag.items() if v],
                        'target_difference':y,'rank':len(piv),'samples':len(samples)}
            continue
        k=next(i for i,a in enumerate(x) if a);a=pow(x[k],-1,p)
        piv[k]=([a*v%p for v in x],a*y%p,{i:a*v%p for i,v in tag.items() if v})
    c=[0]*q
    for k,(row,b,_) in sorted(piv.items(),reverse=True):c[k]=(b-sum(a*v for a,v in zip(row,c)))%p
    return {'status':'candidate','coefficients':tuple(c),'rank':len(piv),'samples':len(samples)}


def verify_breaker(n, occurrence, q, p, measure, breaker):
    a=[0]*q;b=0
    for z,c in breaker:
        c=index(c)%p;r=tuple(measure(z))
        if len(r)!=q:raise ValueError('measurement dimension')
        a=[(u+c*v)%p for u,v in zip(a,r)];b=(b+c*target_value(n,occurrence,z,p))%p
    return not any(a) and b!=0


def first_refutation(n, occurrence, p, measure, coefficients, points):
    for z in points:
        z=tuple(z);r=tuple(measure(z))
        if len(r)!=len(coefficients):raise ValueError('measurement dimension')
        if (sum(a*b for a,b in zip(coefficients,r))-target_value(n,occurrence,z,p))%p:return z
    return None


def random_calibration(n, occurrence, q, p, measure, rng, validation=4):
    """One-sided false acceptance bound min(1,b/p)^validation, conditional
    on a fixed actual source, a nonzero residual polynomial and independent
    uniform validation probes. Inconsistent transcripts are exact breakers.
    """
    if validation<1:raise ValueError('positive validation count')
    occurrence=tuple(occurrence);b=len(occurrence)
    def points(k):
        return (tuple(rng.randrange(p) for _ in range(b)) for _ in range(k))
    R=calibrate(n,occurrence,q,p,measure,points(q+1))
    if R['status']=='candidate':
        w=first_refutation(n,occurrence,p,measure,R['coefficients'],points(validation))
        R['status']='refuted' if w is not None else 'probabilistic'
        if w is not None:R['witness']=w
        R['false_accept_bound']=min(Fraction(1),Fraction(b,p))**validation
    return R


def verify_cube(n, occurrence, p, measure, coefficients, cap=None):
    """Exact multiaffine identity replay; exponential in occurrence count."""
    occurrence=tuple(occurrence)
    if cap is not None and 2**len(occurrence)>cap:raise RuntimeError('identity replay cap; unresolved')
    return first_refutation(n,occurrence,p,measure,coefficients,product((0,1),repeat=len(occurrence))) is None


def cone_certificate(measurements, targets):
    """Exact rational reference for a finite cone. On success gives a
    zero-set surrogate; on failure gives two nonnegative source mixtures
    with identical measurement vector and different zero status.
    Enumerates affinely independent convex supports (not a fast LP solver).
    """
    from sympy import Matrix, Rational, zeros, ones
    M=[Matrix(len(v),1,[Rational(x) for x in v]) for v in measurements]
    t=[Rational(x) for x in targets]
    if len(M)!=len(t) or not M or any(x<0 for x in t):raise ValueError('finite nonnegative target family required')
    q=M[0].rows
    if any(v.rows!=q for v in M):raise ValueError('measurement dimension')
    I0=[i for i,x in enumerate(t) if x==0];I1=[i for i,x in enumerate(t) if x>0]
    if not I1:return {'status':'surrogate','coefficients':tuple(zeros(q,1))}
    Z=Matrix.hstack(*(M[i] for i in I0)) if I0 else zeros(q,0)
    ns=Z.T.nullspace();Q=Matrix.vstack(*(v.T for v in ns)) if ns else zeros(0,q)
    Y=[Q*M[i] for i in I1];d=Q.rows
    for k in range(1,min(d+1,len(Y))+1):
        for S in combinations(range(len(Y)),k):
            A=Matrix.hstack(*(Y[i] for i in S));B=A.T*A
            K=B.row_join(-ones(k,1)).col_join(ones(1,k).row_join(zeros(1,1)))
            if not K.det():continue
            sol=K.inv()*zeros(k,1).col_join(ones(1,1));lam=sol[:k]
            if any(a<0 for a in lam):continue
            u=A*Matrix(lam);s=(u.T*u)[0]
            if any((u.T*v)[0]<s for v in Y):continue
            if s:
                c=Q.T*u/s
                assert all((c.T*M[i])[0]==0 for i in I0) and all((c.T*M[i])[0]>=1 for i in I1)
                return {'status':'surrogate','coefficients':tuple(c)}
            high=zeros(len(M),1);low=zeros(len(M),1)
            for j,a in zip(S,lam):high[I1[j]]=a
            v=Matrix.hstack(*M)*high
            if I0:
                w,params=Z.gauss_jordan_solve(v);w=w.subs({a:0 for a in params})
                for i,a in zip(I0,w):
                    if a>=0:low[i]=a
                    else:high[i]=-a
            else:assert not any(v)
            return {'status':'collision','positive':tuple(high),'zero':tuple(low)}
    raise AssertionError('missing closest-point support')


def copy_map(n, occurrence, rows):
    """Classify a nonnegative linear replacement on the Boolean cube.
    All variables must occur at least twice. Return one coordinate index or
    None (zero) per variable if its occurrence tensor is supported on the
    target consistency diagonal; return False otherwise.
    """
    occurrence=tuple(occurrence);rows=[tuple(Fraction(x) for x in a) for a in rows]
    if n<1 or len(rows)!=len(occurrence) or any(not 0<=v<n for v in occurrence):raise ValueError('source')
    if any(occurrence.count(v)<2 for v in range(n)):raise ValueError('repeated occurrence promise required')
    if any(len(a)!=n or any(x<0 for x in a) or sum(a)>1 for a in rows):raise ValueError('not cube-valued linear map')
    ans=[]
    for v in range(n):
        G=[a for a,j in zip(rows,occurrence) if j==v];a=G[0]
        if any(b!=a for b in G):return False
        if not any(a):ans.append(None)
        elif a.count(1)==1 and a.count(0)==n-1:ans.append(a.index(1))
        else:return False
    return tuple(ans)


def copy_overlap(a,b):
    """Exact coefficient-tensor overlap of two homogeneous Boolean copy maps.
    Every original variable has at least one occurrence. Each map is a tuple
    assigning its output bit to an input index, or None for fixed zero.
    The domain of each map is the full n-bit cube. Repeated occurrences are
    consistent, so their number does not affect this overlap.
    """
    a=tuple(a);b=tuple(b);n=len(a)
    if len(b)!=n or any(v is not None and not 0<=v<n for v in a+b):raise ValueError('copy map')
    parent=list(range(n+1)) # last vertex is the fixed-zero anchor
    def root(i):
        while parent[i]!=i:parent[i]=parent[parent[i]];i=parent[i]
        return i
    def union(i,j):parent[root(i)]=root(j)
    for m in (a,b):
        first={}
        for i,v in enumerate(m):
            if v is None:union(i,n)
            elif v in first:union(i,first[v])
            else:first[v]=i
    c=len({root(i) for i in range(n+1)})-1
    r=len({v for v in a if v is not None});s=len({v for v in b if v is not None})
    return 2**(2*n-r-s+c)


def exact_copy_recovery(maps,n):
    """Deterministic exact rational recovery certificate via pairwise overlaps.
    This is restricted to supplied copy maps, not general deformation jets.
    """
    from sympy import Matrix
    maps=[tuple(m) for m in maps];I=tuple(range(n));q=len(maps)
    if any(len(m)!=n for m in maps):raise ValueError('dimension')
    G=Matrix(q,q,lambda i,j:copy_overlap(maps[i],maps[j]))
    b=Matrix(q,1,lambda i,j:copy_overlap(maps[i],I))
    a,params=G.gauss_jordan_solve(b);a=a.subs({t:0 for t in params})
    residual=2**n-(a.T*b)[0]
    assert residual>=0
    return {'status':'exact' if residual==0 else 'no_relation','coefficients':tuple(a),'residual_norm_squared':residual}
