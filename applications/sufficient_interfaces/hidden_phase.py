"""Recover the multiplier space of the affine-scrambled verifier phase."""
from itertools import combinations
from random import Random
from functools import cache
from verifier import basis,units,null,act,dot,mul,prs,source,mix,evaluate,signed,count

def recover(P,N):
    P=cache(P)
    E=units(N)
    def second(a,b,x): return P(x)^P(x^a)^P(x^b)^P(x^a^b)
    M={}
    for i,j in prs(N):
        M[i,j]=sum(v*(second(E[i],E[j],v)^second(E[i],E[j],0)) for v in E)
    def pfs():
        for i,j,k,l in combinations(range(N),4):
            yield (mul(M[i,j],M[k,l],N)^mul(M[i,k],M[j,l],N)
                   ^mul(M[i,l],M[j,k],N))
    R=basis(pfs())
    linear=[w for w in R.values() if w<(1<<N)]
    Y=null(linear,N)
    # Check all second multiplier differences, affine by deg P <= 3.
    if any(second(a,b,x) for a,b in combinations(Y,2) for x in E+[0]):
        raise ValueError('nonlinear multiplier')
    X=[]
    for v in E:
        if len(basis(Y+X+[v]))>len(Y)+len(X): X.append(v)
    n=len(X)
    Q=[]
    for a in Y:
        def f(x): return P(x)^P(x^a)
        Q.append((f(0)<<n) + sum((f(v)^f(0))<<i for i,v in enumerate(X))+
                 sum((f(X[i]^X[j])^f(X[i])^f(X[j])^f(0))<<(n+1+k)
                     for k,(i,j) in enumerate(prs(n))))
    return X,Y,Q

def certify(P,N):
    X,Y,Q=recover(P,N)
    n=len(X)
    B,_,edges,*_=signed(Q,n)
    c,cubes,_=count(n,edges)
    from verifier import dual
    inv=dual(B)
    for m,v in cubes:
        free=[act(X,inv[i]) for i in range(n) if not m>>i&1]
        base=act(X,act(inv,v))
        for degree in range(4):
            for S in combinations(free,degree):
                x=base
                for a in S: x^=a
                if P(x): raise ValueError("residual sign")
    return X,Y,c

if __name__=='__main__':
    for sizes,mode in [([2,2],'signed'),([2,3],'shift'),([2,2,2],'shift')]:
        n=sum(sizes)
        rows=source(sizes,56,mode)
        # Include a redundant multiplier to check that the kernel is retained.
        rows.append(rows[0]^rows[1])
        N=n+len(rows)
        rng=Random(704)
        columns=mix(units(N),rng)
        offset=rng.randrange(1<<N)
        def P(x):
            w=act(columns,x)^offset
            z=w&((1<<n)-1)
            return dot(w>>n,sum(evaluate(q,z,n)<<i for i,q in enumerate(rows)))
        X,Y,c=certify(P,N)
        assert len(X)==n and len(Y)==len(rows)
        assert all((act(columns,y)&((1<<n)-1))==0 for y in Y)
        assert c==sum(all(not evaluate(q,x,n) for q in rows) for x in range(1<<n))
        if N<=13:
            assert c<<len(Y)==sum(1-2*P(v) for v in range(1<<N))
        print('blocks',sizes,'mode',mode,'ambient',N,'multiplier dimension',len(Y),
              'witnesses',c,'phase sum',c<<len(Y))
