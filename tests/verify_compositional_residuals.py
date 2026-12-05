"""Independent finite set-span oracles for CR.01–05; standard library only.

Run directly. These small enumerations deliberately do not use HNF or a
production compiler. They test the written identities, not a complexity claim.
"""
import itertools as it, random, math, time
rng=random.Random(271828)
def zero(n): return (0,)*n
def add(u,v,m): return tuple((a+b)%m for a,b in zip(u,v))
def mul(a,v,m): return tuple((a*b)%m for b in v)
def matvec(A,v,m): return tuple(sum(a*b for a,b in zip(row,v))%m for row in A)
def span(vs,n,m):
    M={zero(n)}
    for v in vs:
        if v in M: continue
        old=M
        M={add(x,mul(a,v,m),m) for x in old for a in range(m)}
    return M
def gens(M,n,m):
    G=[]; N={zero(n)}
    for v in sorted(M):
        if v not in N:
            G.append(v)
            N={add(x,mul(a,v,m),m) for x in N for a in range(m)}
    return G
def closure(S,A,n,m):
    M=set(S); depth=0
    while True:
        N=span(it.chain(gens(M,n,m),(matvec(a,v,m) for a in A for v in gens(M,n,m))),n,m)
        if N==M: return M,depth
        M=N; depth+=1
def powerlength(n,p):
    a=0
    while n>1:
        assert n%p==0
        n//=p; a+=1
    return a
def randmat(n,k,m):
    return tuple(tuple(rng.randrange(m) for _ in range(k)) for _ in range(n))
def matmul(A,B,m):
    return tuple(tuple(sum(a*b for a,b in zip(row,col))%m for col in zip(*B)) for row in A)
def subs(mask):
    return [j for j in range(mask+1) if j&mask==j]
stats=dict(systems=0,subsets=0,zero_certificates=0,nonzero=0,horizons=0,pruning=0,port_systems=0,port_layers=0,port_horizons=0)
start=time.time()
for rep in range(96):
    p,e,n= rng.choice([(2,1,4),(2,2,3),(3,1,3),(2,3,2),(3,2,2)])
    m=p**e
    A0=[randmat(n,n,m)] if rep%3==0 else []
    D,_=closure(span([tuple(rng.randrange(m) for _ in range(n))],n,m),A0,n,m)
    # use sparse maps to make zeros/nonzeros common
    colors=[]
    for i in range(3):
        a=[[0]*n for _ in range(n)]
        for j in range(1+rep%3):
            a[rng.randrange(n)][rng.randrange(n)]=rng.randrange(m)
        colors.append(tuple(map(tuple,a)))
    Ds={mask:closure(D,A0+[colors[i] for i in range(3) if mask>>i&1],n,m)[0] for mask in range(8)}
    S={0:D!={zero(n)}}
    for mask in range(1,8):
        pred=[mask^(1<<i) for i in range(3) if mask>>i&1]
        L=span((v for j in pred for v in gens(Ds[j],n,m)),n,m)
        cross=[matvec(colors[i],v,m) for i in range(3) if mask>>i&1 for v in gens(Ds[mask^(1<<i)],n,m)]
        is_nonzero=Ds[mask]!=L
        assert is_nonzero==any(v not in L for v in cross)
        # first-entry maps really descend on the lower quotient
        for i in range(3):
            if not mask>>i&1: continue
            prev=mask^(1<<i)
            lower=span((v for j in subs(prev) if j!=prev for v in gens(Ds[j],n,m)),n,m)
            assert all(matvec(colors[i],v,m) in L for v in gens(lower,n,m))
        S[mask]=is_nonzero
        if is_nonzero:
            assert any(S[j] for j in pred)
            stats["nonzero"]+=1
        else:
            stats["zero_certificates"]+=1
        h=powerlength(len(Ds[mask])//len(span(it.chain(gens(L,n,m),(mul(p,v,m) for v in gens(Ds[mask],n,m))),n,m)),p)
        got,depth=closure(L,A0+[colors[i] for i in range(3) if mask>>i&1],n,m)
        assert got==Ds[mask] and depth<=h
        assert not is_nonzero or mask.bit_count()<=n-1
        stats["subsets"]+=1;stats["horizons"]+=1;stats["pruning"]+=1
    stats["systems"]+=1
# rank-one/two port factorization
for rep in range(72):
    p,e,n= rng.choice([(2,1,5),(2,2,3),(3,1,4),(2,3,2)])
    m=p**e
    A0=[randmat(n,n,m)] if rep%2==0 else []
    L,_=closure(span([tuple(rng.randrange(m) for _ in range(n))],n,m),A0,n,m)
    ranks=[1,1] if rep%3 else [1,2]
    Bs=[randmat(n,r,m) for r in ranks]; Cs=[randmat(r,n,m) for r in ranks]
    edits=[matmul(B,C,m) for B,C in zip(Bs,Cs)]
    ambient=L
    Ps=[span((matvec(C,v,m) for v in gens(L,n,m)),r,m) for C,r in zip(Cs,ranks)]
    seed=[set(P) for P in Ps]
    depth=0
    while True:
        ambient_next,_=closure(span(it.chain(gens(ambient,n,m),(matvec(E,v,m) for E in edits for v in gens(ambient,n,m))),n,m),A0,n,m)
        # source-directed one-port vector expansions with baseline saturation
        emitted,_=closure(span((matvec(B,v,m) for B,P,r in zip(Bs,Ps,ranks) for v in gens(P,r,m)),n,m),A0,n,m)
        port_reconstruct=span(it.chain(gens(L,n,m),gens(emitted,n,m)),n,m)
        assert ambient_next==port_reconstruct
        Ps_next=[span(it.chain(gens(P,r,m),(matvec(C,v,m) for v in gens(emitted,n,m))),r,m) for C,P,r in zip(Cs,Ps,ranks)]
        for C,P,r in zip(Cs,Ps_next,ranks):
            assert P==span((matvec(C,v,m) for v in gens(ambient_next,n,m)),r,m)
        stats["port_layers"]+=1
        if ambient_next==ambient:
            assert Ps_next==Ps
            break
        depth+=1; ambient=ambient_next;Ps=Ps_next
    full,_=closure(L,A0+edits,n,m)
    assert full==ambient and depth<=sum(ranks)
    h=sum(powerlength(len(P)//len(span(it.chain(gens(S,r,m),(mul(p,v,m) for v in gens(P,r,m))),r,m)),p) for P,S,r in zip(Ps,seed,ranks))
    assert depth<=h+1
    stats["port_systems"]+=1;stats["port_horizons"]+=1
print(stats,"seconds",time.time()-start)
# independently compare descending core with complete future-output partition
rng2=random.Random(314159)
cores=0; strict=0; pair_checks=0
for rep in range(64):
    p,e,n=rng2.choice([(2,1,4),(2,2,2),(3,1,3)])
    m=p**e
    seed=tuple(rng2.randrange(m) for _ in range(n))
    D=span([seed],n,m)
    A0=[]
    A=randmat(n,n,m); B=randmat(n,n,m)
    da=closure(D,[A],n,m)[0]; db=closure(D,[B],n,m)[0]
    L=span(it.chain(gens(da,n,m),gens(db,n,m)),n,m)
    M=closure(D,[A,B],n,m)[0]
    N=set(L)
    while True:
        N1={x for x in N if matvec(A,x,m) in N and matvec(B,x,m) in N}
        if N1==N: break
        N=N1
    # partition refinement of full attained additive carrier, no kernel computation
    reps={}
    for x in sorted(M):
        cls=min(add(x,l,m) for l in L)
        reps[x]=cls
    while True:
        signature={x:(reps[x],reps[matvec(A,x,m)],reps[matvec(B,x,m)]) for x in M}
        sigmap={s:i for i,s in enumerate(sorted(set(signature.values())))}
        nextrep={x:sigmap[s] for x,s in signature.items()}
        if len(set(reps.values()))==len(sigmap):
            reps=nextrep; break
        reps=nextrep
    assert len(set(reps.values()))==len(M)//len(N)
    for x in M:
        for y in M:
            assert (reps[x]==reps[y])==(add(x,mul(-1,y,m),m) in N)
            pair_checks+=1
    if N!=L: strict+=1
    cores+=1
# sharp example for d up to 8
chain=[]
for n in range(3,9):
    m=2
    A=tuple(tuple(int(i==j+1 and i<n-1) for j in range(n)) for i in range(n))
    B=tuple(tuple(int(i==n-1 and j==n-2) for j in range(n)) for i in range(n))
    D=span([(1,)+(0,)*(n-1)],n,m)
    da=closure(D,[A],n,m)[0];db=closure(D,[B],n,m)[0]
    L=span(it.chain(gens(da,n,m),gens(db,n,m)),n,m)
    M=closure(D,[A,B],n,m)[0]
    N=set(L)
    while True:
        N1={x for x in N if matvec(A,x,m) in N and matvec(B,x,m) in N}
        if N1==N:break
        N=N1
    assert len(M)==2**n and len(L)==2**(n-1) and len(N)==1
    chain.append((n,len(M)//len(L),len(M)//len(N)))
print({"core_systems":cores,"strict_core":strict,"pair_checks":pair_checks,"chain":chain})
def scale_mat(a,A,m):return tuple(mul(a,row,m) for row in A)
def addspace(X,Y,n,m):return span(it.chain(gens(X,n,m),gens(Y,n,m)),n,m)
weighted_systems=0;weighted_checks=0;weighted_suppress=0
rng3=random.Random(1618033)
for rep in range(36):
    p,e,n=rng3.choice([(2,2,3),(3,1,3),(2,3,2),(2,1,4)])
    m=p**e
    A0=[randmat(n,n,m)] if rep%2 else []
    D,_=closure(span([tuple(rng3.randrange(m) for _ in range(n))],n,m),A0,n,m)
    A=[randmat(n,n,m) for _ in range(3)]
    # source unweighted short-word count chart
    layer={(0,0,0):D}; chart=dict(layer)
    for ell in range(1,n):
        new={}
        for c,M in layer.items():
            for i,T in [(-1,T) for T in A0]+list(enumerate(A)):
                c1=tuple(a+(j==i) for j,a in enumerate(c))
                image=span((matvec(T,v,m) for v in gens(M,n,m)),n,m)
                new[c1]=addspace(new.get(c1,{zero(n)}),image,n,m)
        layer=new
        for c,M in layer.items():
            chart[c]=addspace(chart.get(c,{zero(n)}),M,n,m)
    for weights in [(0,0,0),(1,0,1),(0,2,0),(e,0,0),(1,1,1)]:
        weighted={}
        for mask in range(8):
            Ts=A0+[scale_mat(p**weights[i],A[i],m) for i in range(3) if mask>>i&1]
            actual=closure(D,Ts,n,m)[0]
            retained=[mul(p**sum(c[i]*weights[i] for i in range(3)),v,m)
                      for c,M in chart.items() if all(not a or mask>>i&1 for i,a in enumerate(c))
                      for v in gens(M,n,m)]
            assert span(retained,n,m)==actual
            weighted[mask]=actual;weighted_checks+=1
            if mask and sum(weights[i] for i in range(3) if mask>>i&1)>=e:
                L=span((v for j in subs(mask) if j!=mask for v in gens(weighted[j],n,m)),n,m)
                assert L==actual;weighted_suppress+=1
    weighted_systems+=1
print({"weighted_systems":weighted_systems,"weighted_subset_checks":weighted_checks,"suppression_checks":weighted_suppress})
# Pair Euler identity and explicit higher overlap example over F2
def coord(n,i):return tuple(int(j==i) for j in range(n))
def edge(n,i,j):return tuple(tuple(int((r,c)==(i,j)) for c in range(n)) for r in range(n))
def matadd(A,B,m):return tuple(add(x,y,m) for x,y in zip(A,B))
examples={}
n=3;m=2;D=span([coord(n,0)],n,m)
A=edge(n,1,0);B=edge(n,2,0);C=matadd(A,B,m)
Ds={mask:closure(D,[T for i,T in enumerate([A,B,C]) if mask>>i&1],n,m)[0] for mask in range(8)}
ell={j:powerlength(len(M),2) for j,M in Ds.items()}
chi=sum((-1)**(3-j.bit_count())*ell[j] for j in range(8))
assert chi==-1 and Ds[7]==addspace(Ds[3],Ds[5],n,m)
# identical nontrivial extensions: positive alternating count without a third-order consequence
Ds={mask:closure(D,[A] if mask else [],n,m)[0] for mask in range(8)}
ell2={j:powerlength(len(M),2) for j,M in Ds.items()}
chi2=sum((-1)**(3-j.bit_count())*ell2[j] for j in range(8))
assert chi2==1 and Ds[7]==Ds[1]
print({"three_distinct_lines_euler":chi,"identical_three_extensions_euler":chi2})

# dual port and latent core: compare to direct descending invariant core
def trans(A):return tuple(zip(*A))
def dot(x,y,m):return sum(a*b for a,b in zip(x,y))%m
def ann(M,n,m):
    G=gens(M,n,m)
    return {x for x in it.product(range(m),repeat=n) if all(dot(x,v,m)==0 for v in G)}
dual_stats={"systems":0,"dual_layers":0,"latent_nonzero":0,"distinguishable_differences":0,"profile_checks":0}
rng4=random.Random(141421)
for rep in range(96):
    p,e,n=rng4.choice([(2,1,4),(3,1,3),(2,2,3),(2,3,2)])
    m=p**e
    A0=[randmat(n,n,m)] if rep%2==0 else []
    L,_=closure(span([tuple(rng4.randrange(m) for _ in range(n))],n,m),A0,n,m)
    ranks=[1,1] if rep%3 else [1,2]
    Bs=[randmat(n,r,m) for r in ranks]; Cs=[randmat(r,n,m) for r in ranks]
    edits=[matmul(B,C,m) for B,C in zip(Bs,Cs)]
    M,_=closure(L,A0+edits,n,m)
    N=set(L)
    while True:
        N1={x for x in N if all(matvec(T,x,m) in N for T in A0+edits)}
        if N1==N:break
        N=N1
    base=ann(L,n,m)
    Adual=[trans(T) for T in A0]
    # transpose ports: C_i^T B_i^T
    dualB=[trans(C) for C in Cs];dualC=[trans(B) for B in Bs]
    Ps=[span((matvec(C,v,m) for v in gens(base,n,m)),r,m) for C,r in zip(dualC,ranks)]
    O=base
    for k in range(sum(ranks)):
        emitted,_=closure(span((matvec(B,v,m) for B,P,r in zip(dualB,Ps,ranks) for v in gens(P,r,m)),n,m),Adual,n,m)
        O=addspace(base,emitted,n,m)
        Ps=[span((matvec(C,v,m) for v in gens(O,n,m)),r,m) for C,r in zip(dualC,ranks)]
        dual_stats["dual_layers"]+=1
    exact=closure(base,[trans(T) for T in A0+edits],n,m)[0]
    assert O==exact
    assert N==M&ann(O,n,m)
    G=gens(O,n,m)
    # complete profile and latent profile via actual emitted rows only
    prof=lambda x:tuple(dot(x,v,m) for v in G)
    assert len({prof(x) for x in M})==len(M)//len(N)
    H=gens(emitted,n,m)
    assert len({tuple(dot(x,v,m) for v in H) for x in L})==len(L)//len(N)
    if N!=L:dual_stats["latent_nonzero"]+=1
    dual_stats["distinguishable_differences"]+=len(M)-len(N)
    dual_stats["profile_checks"]+=2
    dual_stats["systems"]+=1
print(dual_stats)
