"""Independent finite affine-fiber and direct image checks for CR.17–18."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"src"))
from image_frontier import (acquire,replay,contains,invertible,certificate_plan,
    certificate_prices,certificate_queries,verify_certificate,acquire_closure,valuation)
from sympy import Matrix,eye,ZZ
from sympy.matrices.normalforms import hermite_normal_form,smith_normal_form


def bitidx(bits):
    while bits:
        b=bits&-bits
        yield b.bit_length()-1
        bits^=b


def logp(n,p):
    t=0
    while n>1:
        assert n%p==0
        t+=1;n//=p
    return t


def rank_mod(vs,p,n):
    rows={}
    for v in vs:
        assert len(v)==n
        a=[x%p for x in v]
        for j,b in sorted(rows.items()):
            q=a[j]
            if q:a=[(x-q*y)%p for x,y in zip(a,b)]
        for j,x in enumerate(a):
            if x:
                rows[j]=[y*pow(x,-1,p)%p for y in a];break
    return len(rows)


def subgroups(p,e,n):
    """Generate EVERY subgroup by all order-p quotient extensions."""
    m=p**e;V=list(product(range(m),repeat=n))
    ind={v:i for i,v in enumerate(V)};N=len(V);full=(1<<N)-1
    add=[[ind[tuple((x+y)%m for x,y in zip(v,w))] for w in V] for v in V]
    pm=[ind[tuple(p*x%m for x in v)] for v in V]
    seen={1};stack=[1]
    while stack:
        H=stack.pop();elts=list(bitidx(H));pending=full^H
        while pending:
            v=(pending&-pending).bit_length()-1
            if not (H>>pm[v]&1):
                pending&=~sum(1<<add[v][h] for h in elts)
                continue
            new=H;a=v
            for _ in range(1,p):
                new|=sum(1<<add[a][h] for h in elts)
                a=add[a][v]
            pending&=~new
            if new not in seen:
                seen.add(new);stack.append(new)
    return V,add,seen


def direct_image(A,r,k,p,e):
    m=p**e
    cols=list(zip(*(A[i*k:(i+1)*k] for i in range(r))))
    return frozenset(tuple(sum(c[j]*x[i] for j,x in enumerate(cols))%m
                           for i in range(r))
                     for c in product(range(m),repeat=k))


def exhaustive(p,e,r,k):
    m=p**e;n=r*k
    V,add,G=subgroups(p,e,n);full=(1<<len(V))-1
    images=[direct_image(A,r,k,p,e) for A in V]
    expected={}
    for N in set(images):
        t=logp(sum(all(p*x%m==0 for x in v) for v in N),p)
        u=rank_mod(N,p,r)
        expected[N]=(k*(r-u)+u*(u+1)//2,
                     k*(e*r-logp(len(N),p))+t*(t+1)//2)
    observed={N:[n,e*n,False] for N in expected}
    checked=certs=0
    for H in G:
        h=list(bitidx(H))
        # H is an unknown-direction subgroup. Its annihilator is the
        # scalar transcript C. C[p] is dual to E/(H+pE).
        q=n-rank_mod([V[j] for j in h],p,n)
        digits=e*n-logp(len(h),p)
        pending=full
        while pending:
            j=(pending&-pending).bit_length()-1
            cos=[add[j][i] for i in h]
            pending&=~sum(1<<i for i in cos)
            checked+=1;N=images[j]
            if all(images[i]==N for i in cos):
                certs+=1;eq,el=expected[N]
                assert q>=eq and digits>=el
                observed[N][0]=min(observed[N][0],q)
                observed[N][1]=min(observed[N][1],digits)
                if q==eq and digits==el:observed[N][2]=True
    for N,obs in observed.items():
        assert obs==[*expected[N],True]
    queries=digits=0;optimal_q=optimal_d=0
    for A,N in zip(V,images):
        def oracle(j,f):
            return sum(f[i]*A[i*k+j] for i in range(r))%m
        U,a,info=acquire(k,r,p,e,oracle)
        assert N==frozenset(v for v in product(range(m),repeat=r)
                            if contains(U,a,v,p,e))
        q,l=certificate_prices(a,k,p,e)
        assert (q,l)==expected[N]
        assert info["queries"]>=q and info["digits"]>=l
        assert replay(k,r,p,e,oracle,info["receipt"])[:2]==(U,a)
        F,b,P=certificate_plan([list(A[i*k:(i+1)*k]) for i in range(r)],p,e)
        assert b==a
        def source(x,f):
            return sum(f[i]*sum(A[i*k+j]*x[j] for j in range(k))
                       for i in range(r))%m
        assert verify_certificate(F,b,P,p,e,source)
        queries+=info["queries"];digits+=info["digits"]
        optimal_q+=info["queries"]==q;optimal_d+=info["digits"]==l
    return dict(p=p,e=e,r=r,k=k,matrices=len(V),subgroups=len(G),
        affine_fibers=checked,constant_image_fibers=certs,images=len(expected),
        adaptive_queries=queries,adaptive_digits=digits,
        optimal_adaptive_query=optimal_q,optimal_adaptive_digits=optimal_d)


def larger():
    rng=Random(17018)
    stats=dict(systems=0,queries=0,digits=0,certificate_queries=0,
               certificate_digits=0,entry_count=0)
    for rep in range(200):
        p,e,r,k=rng.choice([2,3,5]),rng.randrange(1,5),rng.randrange(1,9),rng.randrange(1,9)
        m=p**e
        A=[[rng.randrange(m) for j in range(k)] for i in range(r)]
        if rep%3==0:
            A=[[x*p**rng.randrange(e+1)%m for x in row] for row in A]
        def oracle(j,f):return sum(f[i]*A[i][j] for i in range(r))%m
        U,a,info=acquire(k,r,p,e,oracle)
        assert invertible(U,p)
        # Independent integer-lattice HNF index + containment certify image.
        H=hermite_normal_form(Matrix(A).row_join(m*eye(r)))
        assert abs(int(H.det()))==p**sum(a)
        assert all(contains(U,a,col,p,e) for col in zip(*A))
        F,b,P=certificate_plan(A,p,e)
        assert a==b and invertible(F,p)
        assert all(contains(F,b,col,p,e) for col in zip(*A))
        def source(x,f):
            return sum(f[i]*sum(A[i][j]*x[j] for j in range(k))
                       for i in range(r))%m
        assert verify_certificate(F,b,P,p,e,source)
        q,l=certificate_prices(a,k,p,e)
        assert info["queries"]>=q and info["digits"]>=l
        stats["systems"]+=1;stats["queries"]+=info["queries"]
        stats["digits"]+=info["digits"];stats["certificate_queries"]+=q
        stats["certificate_digits"]+=l;stats["entry_count"]+=r*k
    return stats


def boundaries():
    for r in range(1,6):
        U,a,info=acquire(0,r,2,3,lambda j,f:1//0)
        F,b,P=certificate_plan([[] for _ in range(r)],2,3)
        assert a==b==[3]*r and verify_certificate(F,b,P,2,3,lambda x,f:1//0)
    A=[[1,0],[0,2]];p,e=2,2;m=4
    def source(x,f):
        return sum(f[i]*sum(A[i][j]*x[j] for j in range(2)) for i in range(2))%m
    U,a,P=certificate_plan(A,p,e)
    assert verify_certificate(U,a,P,p,e,source)
    assert not verify_certificate(U,a,P,p,e,lambda x,f:0)
    try:
        certificate_queries([[1,0],[1,0]],a,P,p,e)
        raise AssertionError("singular frame accepted")
    except ValueError:pass
    def oracle(j,f):return source(tuple(int(i==j) for i in range(2)),f)
    _,_,info=acquire(2,2,p,e,oracle)
    bad=[list(s) for s in info["receipt"]]
    f,z=bad[0][0];bad[0][0]=(f,(z+1)%m)
    for receipt in (bad,info["receipt"][:-1]):
        try:
            replay(2,2,p,e,oracle,receipt)
            raise AssertionError("bad receipt accepted")
        except ValueError:pass
    try:
        # Second column has a nonprimitive probe after seeing (2,0).
        acquire(2,1,2,2,lambda j,f:2 if j==0 else 1)
        raise AssertionError("invalid residue return accepted")
    except ValueError:pass
    print("zero-input fixtures",5,"negative checks",5)



def conditional_images():
    """Exact existential and universal image implications, no source prior."""
    rng=Random(1616);checks=unique_checks=0
    for p,e in [(2,1),(2,2),(3,1)]:
        m=p**e;r=k=2;n=4
        V,add,G=subgroups(p,e,n);G=sorted(G)
        images=[direct_image(A,r,k,p,e) for A in V]
        candidates=sorted(set(images),key=lambda S:(len(S),sorted(S)))
        def pairing(x,y):return sum(a*b for a,b in zip(x,y))%m
        Bs={}
        for N in candidates:
            ann=[f for f in product(range(m),repeat=r)
                 if all(pairing(f,x)==0 for x in N)]
            Bs[N]=[q for q in V if all(tuple(q[i*k+j] for i in range(r)) in ann
                                       for j in range(k))]
        for rep in range(32):
            H=list(bitidx(rng.choice(G)));a=rng.randrange(len(V))
            C={q for q in V if all(pairing(q,V[j])==0 for j in H)}
            cos=[add[a][j] for j in H]
            poss=[images[i] for i in cos]
            for N in candidates:
                B=Bs[N]
                forced=all(q in C and pairing(q,V[a])==0 for q in B)
                possible=all(pairing(q,V[a])==0 for q in B if q in C)
                assert forced==all(S<=N for S in poss)
                assert possible==any(S<=N for S in poss)
                checks+=1
                if forced:
                    maximal=[P for P in candidates if P<N
                             and not any(P<Q<N for Q in candidates)]
                    no_lower=all(any(q in C and pairing(q,V[a])!=0 for q in Bs[P])
                                 for P in maximal)
                    assert no_lower==all(S==N for S in poss)
                    unique_checks+=1
    print("conditional images",checks,"forced equality checks",unique_checks)
    # One fixed unknown in a linear family versus independent switching.
    # Exterior multiplication on basis (1,x,y,x^y), in characteristic two.
    x=(0,1,0,0);y=(0,0,1,0);one=(1,0,0,0)
    def T(a,b,v):
        return (0,a*v[0]%2,b*v[0]%2,(a*v[2]+b*v[1])%2)
    for a,b in product(range(2),repeat=2):
        assert T(a,b,T(a,b,one))==(0,0,0,0)
    assert T(0,1,T(1,0,one))==(0,0,0,1)
    print("fixed-versus-switching breaker passed")


def closure_checks():
    rng=Random(1816)
    stats=dict(systems=0,stages=0,queries=0,digits=0,
               fresh_boundary_queries=0,fresh_boundary_digits=0)
    for rep in range(80):
        p,e,d=rng.choice([2,3,5]),rng.randrange(1,4),rng.randrange(1,7)
        m=p**e
        seeds=[tuple(rng.randrange(m) for i in range(d)) for _ in range(rep%3)]
        Ts=[[[rng.randrange(m) for j in range(d)] for i in range(d)] for _ in range(1+rep%3)]
        if rep%2==0:
            Ts=[[[v if i==j+1 else 0 for j,v in enumerate(row)]
                 for i,row in enumerate(T)] for T in Ts]
        def source(T):
            return lambda x,f:sum(f[i]*sum(T[i][j]*x[j] for j in range(d))
                                  for i in range(d))%m
        ops=[source(T) for T in Ts]
        U,a,info=acquire_closure(d,seeds,ops,p,e)
        H=hermite_normal_form(Matrix(d,len(seeds),lambda i,j:seeds[j][i]).row_join(m*eye(d)))
        lengths=[e*d-logp(abs(int(H.det())),p)]
        fresh_q=fresh_d=0
        while True:
            S=smith_normal_form(H,domain=ZZ)
            aa=[valuation(int(S[i,i]),p,e) for i in range(d)]
            k0=sum(b<e for b in aa)*len(Ts)
            fresh_q+=k0*sum(b>0 for b in aa);fresh_d+=k0*sum(aa)
            H2=hermite_normal_form(H.row_join(Matrix.hstack(*[Matrix(T)*H for T in Ts])))
            lengths.append(e*d-logp(abs(int(H2.det())),p))
            if H2==H:break
            H=H2
        assert lengths==info["lengths"]
        assert p**sum(a)==abs(int(H.det()))
        assert all(contains(U,a,H[:,j],p,e) for j in range(d))
        assert info["queries"]<=fresh_q and info["digits"]<=fresh_d
        V,b,check=acquire_closure(d,seeds,ops,p,e,info["receipt"])
        assert (V,b)==(U,a)
        stats["systems"]+=1;stats["stages"]+=len(info["receipt"])
        stats["queries"]+=info["queries"];stats["digits"]+=info["digits"]
        stats["fresh_boundary_queries"]+=fresh_q;stats["fresh_boundary_digits"]+=fresh_d
    print("relative closure",stats)
    d=32;p=2;e=4
    seeds=[tuple(int(i==j) for i in range(d)) for j in range(d-1)]
    U,a,info=acquire_closure(d,seeds,[lambda x,f:x[0]*f[d-1]%16],p,e)
    assert info["queries"]==1 and sum(a)==0
    U,a,late=acquire_closure(d,seeds,[lambda x,f:x[d-2]*f[d-1]%16],p,e)
    assert late["queries"]==31 and sum(a)==0
    print("early/late full extension queries",info["queries"],late["queries"])


if __name__=="__main__":
    start=time.monotonic()
    for args in [(2,1,2,2),(3,1,2,2),(2,1,2,3),(2,2,2,2)]:
        print(exhaustive(*args),flush=True)
    print(larger(),flush=True)
    boundaries()
    conditional_images()
    closure_checks()
    print("all checks passed",round(time.monotonic()-start,3),"seconds")
