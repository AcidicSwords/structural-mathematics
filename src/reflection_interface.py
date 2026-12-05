"""Exact reflection--Fourier interface for a rectangular grid with deleted edges.

All computations use integer arithmetic modulo primes and CRT. No rounding.
The dense grid Laplacian is NEVER materialized by spectral_count.
"""
from __future__ import annotations
from dataclasses import dataclass
from itertools import combinations
from math import lcm, prod
from typing import Iterable


def grid_edges(a: int, b: int) -> list[tuple[int, int]]:
    if a <= 0 or b <= 0: raise ValueError('positive dimensions required')
    return ([(x*b+y, (x+1)*b+y) for x in range(a-1) for y in range(b)]
            + [(x*b+y, x*b+y+1) for x in range(a) for y in range(b-1)])


def source_edges(a:int,b:int,edge_indices:Iterable[int]) -> list[tuple[int,int]]:
    E=grid_edges(a,b)
    ids=list(edge_indices)
    if len(set(ids))!=len(ids) or any(not 0 <= i < len(E) for i in ids):
        raise ValueError('deleted edges must be distinct, valid graph edges')
    return [E[i] for i in ids]


def bareiss_det(M: list[list[int]]) -> int:
    n=len(M)
    if not n: return 1
    a=[row.copy() for row in M]
    if any(len(r)!=n for r in a): raise ValueError('square')
    sign,prev=1,1
    for k in range(n-1):
        if a[k][k]==0:
            next_row=next((i for i in range(k+1,n) if a[i][k]!=0),None)
            if next_row is None:return 0
            a[k],a[next_row]=a[next_row],a[k]
            sign=-sign
        pivot=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=a[i][j]*pivot-a[i][k]*a[k][j]
                assert num%prev==0, (k,i,j)
                a[i][j]=num//prev
            a[i][k]=0
        prev=pivot
    return sign*a[-1][-1]


def brute_cofactor_count(a:int,b:int,removed:Iterable[tuple[int,int]]=()) -> int:
    n=a*b
    if n<=1:return 1
    drop={tuple(sorted(e)) for e in removed}
    L=[[0]*n for _ in range(n)]
    for i,j in grid_edges(a,b):
        if (i,j) in drop:continue
        L[i][i]+=1;L[j][j]+=1;L[i][j]-=1;L[j][i]-=1
    return bareiss_det([row[:-1] for row in L[:-1]])


def components(a:int,b:int,removed:Iterable[tuple[int,int]]) -> int:
    n=a*b
    parent=list(range(n))
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]];x=parent[x]
        return x
    bad=set(tuple(sorted(e)) for e in removed)
    for i,j in grid_edges(a,b):
        if (i,j) not in bad:parent[find(i)]=find(j)
    return len({find(i) for i in range(n)})


def is_prime(n:int) -> bool:
    if n >= 2**64:
        raise ValueError('deterministic primality guarantee only for p < 2**64')
    if n<2:return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:return n==p
    # Deterministic Miller-Rabin for 64 bit integer.
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        a%=n
        if a==0:continue
        x=pow(a,d,n)
        if x==1 or x==n-1:continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True


def distinct_primes(n:int)->list[int]:
    res=[];d=2
    while d*d<=n:
        if n%d==0:
            res.append(d)
            while n%d==0:n//=d
        d=3 if d==2 else d+2
    if n>1:res.append(n)
    return res


def root_of_order(p:int,order:int)->int:
    assert (p-1)%order==0
    factors=distinct_primes(order)
    for base in range(2,p):
        z=pow(base,(p-1)//order,p)
        if pow(z,order,p)==1 and all(pow(z,order//q,p)!=1 for q in factors):return z
    raise RuntimeError('no root found')


def primes_with_roots(q:int,minimum:int=2**29):
    n=minimum+(1-minimum)%q
    while True:
        if is_prime(n):yield n
        n+=q


def path_modes(n:int,p:int,zeta:int) -> tuple[list[list[int]],list[int],list[int]]:
    # Fourier on the 2n-cycle, restricted to the reflection-even subspace.
    # zeta is a primitive 4n-th root; half-grid characters use odd exponents.
    phis=[]; lambdas=[]; norms=[]
    for j in range(n):
        phi=[(pow(zeta,j*(2*x+1),p)+pow(zeta,-j*(2*x+1),p))%p for x in range(n)]
        lam=(2-pow(zeta,2*j,p)-pow(zeta,-2*j,p))%p
        norm=(4*n if j==0 else 2*n)%p
        phis.append(phi);lambdas.append(lam);norms.append(norm)
    return phis,lambdas,norms


def det_mod(M:list[list[int]],p:int)->int:
    a=[row.copy() for row in M];n=len(a)
    det=1
    for k in range(n):
        pivot=next((i for i in range(k,n) if a[i][k]%p),None)
        if pivot is None:return 0
        if pivot!=k:a[k],a[pivot]=a[pivot],a[k];det=-det
        z=a[k][k]%p;det=det*z%p
        inv=pow(z,-1,p)
        for i in range(k+1,n):
            if not a[i][k]%p:continue
            t=(a[i][k]*inv)%p
            for j in range(k+1,n):a[i][j]=(a[i][j]-t*a[k][j])%p
            a[i][k]=0
    return det%p


def rank_mod(M:list[list[int]],p:int)->int:
    if not M:return 0
    a=[[x%p for x in row] for row in M];n=len(a);m=len(a[0]);col=0;rank=0
    for col in range(m):
        piv=next((i for i in range(rank,n) if a[i][col]),None)
        if piv is None:continue
        a[rank],a[piv]=a[piv],a[rank]
        v=pow(a[rank][col],-1,p)
        for j in range(col,m):a[rank][j]=a[rank][j]*v%p
        for i in range(n):
            if i==rank or not a[i][col]:continue
            t=a[i][col]
            for j in range(col,m):a[i][j]=(a[i][j]-t*a[rank][j])%p
        rank+=1
        if rank==n:break
    return rank


@dataclass
class PrimeCertificate:
    prime:int
    tau_base_mod:int
    tau_modified_mod:int
    transfer:tuple[tuple[int,...],...]
    effective_resistances:tuple[int,...]


def grid_prime_certificate(a:int,b:int,removed:list[tuple[int,int]],p:int)->PrimeCertificate|None:
    n=a*b;r=len(removed)
    q=lcm(4*a,4*b)
    if p<=max(n,4) or p%q!=1:return None
    root=root_of_order(p,q)
    za=pow(root,q//(4*a),p);zb=pow(root,q//(4*b),p)
    fa,la,na=path_modes(a,p,za);fb,lb,nb=path_modes(b,p,zb)
    # Sanity: eigenfunctions orthogonal with the stated norms, including boundary.
    # Project onto all nonconstant modes; the balanced incidence vectors have
    # no constant component.
    K=[[0]*r for _ in range(r)]
    eigen_prod=1
    for i in range(a):
        for j in range(b):
            if i==0 and j==0:continue
            eigen=(la[i]+lb[j])%p
            if eigen==0:return None  # bad prime: semisimple chart not invertible
            eigen_prod=eigen_prod*eigen%p
            factor=pow(eigen*na[i]*nb[j]%p,-1,p)
            vals=[]
            for x,y in removed:
                vx=fa[i][x//b]*fb[j][x%b]
                vy=fa[i][y//b]*fb[j][y%b]
                vals.append((vx-vy)%p)
            for ii in range(r):
                for jj in range(ii,r):K[ii][jj]=(K[ii][jj]+factor*vals[ii]*vals[jj])%p
    for ii in range(r):
        for jj in range(ii):K[ii][jj]=K[jj][ii]
    tau=eigen_prod*pow(n,-1,p)%p
    Iminus=[[((i==j)-K[i][j])%p for j in range(r)] for i in range(r)]
    delta=det_mod(Iminus,p)
    return PrimeCertificate(prime=p,tau_base_mod=tau,tau_modified_mod=tau*delta%p,
        transfer=tuple(tuple(row) for row in K),effective_resistances=tuple(K[i][i] for i in range(r)))


def crt_pair(x:int,M:int,v:int,p:int)->tuple[int,int]:
    if M%p==0:raise ValueError('noncoprime moduli')
    t=((v-x)%p)*pow(M%p,-1,p)%p
    return x+M*t,M*p


def exact_counts(a:int,b:int,removed:list[tuple[int,int]],min_prime:int=2**29,limit_primes:int=200)->dict:
    if a*b <= 0:raise ValueError('empty grid')
    edges=set(grid_edges(a,b))
    if len(removed)!=len(set(removed)) or any(tuple(sorted(e)) not in edges for e in removed):raise ValueError('bad edges')
    if a*b==1:return dict(tau_base=1,tau_modified=1,num_primes=0,bound=1,modulus=1,primes=[])
    q=lcm(4*a,4*b)
    B=4**(a*b-1)  # Hadamard bound: reduced Laplacian is PSD, diagonal <= 4
    c0,c1,M=0,0,1;used=[];skipped=0
    for p in primes_with_roots(q,min_prime):
        cert=grid_prime_certificate(a,b,removed,p)
        if cert is None:
            skipped+=1;continue
        assert M>0
        new0,newM=crt_pair(c0,M,cert.tau_base_mod,p)
        new1,M1=crt_pair(c1,M,cert.tau_modified_mod,p)
        assert M1==newM
        c0,c1,M=new0,new1,newM
        used.append(p)
        if M>B:
            assert 0<=c1<=c0<=B,(c0,c1,B)
            return dict(tau_base=c0,tau_modified=c1,num_primes=len(used),bound=B,
                modulus=M,primes=used,skipped=skipped,removed=[list(x) for x in removed],a=a,b=b)
        if len(used)>=limit_primes:raise RuntimeError('too many primes')


def direct_bruteforce_count(a:int,b:int,removed:list[tuple[int,int]]=[]) -> int:
    edges=[e for e in grid_edges(a,b) if e not in set(removed)]
    n=a*b
    if n==1:return 1
    ct=0
    for I in combinations(edges,n-1):
        parent=list(range(n))
        def find(x):
            while parent[x]!=x:
                parent[x]=parent[parent[x]];x=parent[x]
            return x
        for u,v in I:
            p,q=find(u),find(v)
            if p!=q:parent[p]=q
            else:break
        else:ct+=1
    return ct

if __name__=='__main__':
    import argparse,json
    ap=argparse.ArgumentParser();ap.add_argument('--a',type=int,default=10);ap.add_argument('--b',type=int,default=10)
    ap.add_argument('--remove',type=int,nargs='*',default=[0,5,12]);args=ap.parse_args()
    out=exact_counts(args.a,args.b,source_edges(args.a,args.b,args.remove));print(json.dumps(out,indent=2))


def weighted_cofactor_count(a:int,b:int,modifications:list[tuple[int,int,int]])->int:
    """Reference exact integer cofactor for signed modifications with final nonnegative weights."""
    n=a*b
    E={e:1 for e in grid_edges(a,b)}
    for x,y,w in modifications:
        if x==y:raise ValueError('no self-loops')
        e=tuple(sorted((x,y)))
        E[e]=E.get(e,0)+w
    if any(w<0 for w in E.values()):raise ValueError('negative final weights')
    if n==1:return 1
    L=[[0]*n for _ in range(n)]
    for (x,y),w in E.items():
        L[x][x]+=w;L[y][y]+=w;L[x][y]-=w;L[y][x]-=w
    return bareiss_det([row[:-1] for row in L[:-1]])


def weighted_prime_certificate(a:int,b:int,modifications:list[tuple[int,int,int]],p:int):
    vectors=[(u,v) for u,v,_ in modifications]
    cert=grid_prime_certificate(a,b,vectors,p)
    if cert is None:return None
    r=len(modifications)
    mat=[[((i==j)+modifications[i][2]*cert.transfer[i][j])%p for j in range(r)] for i in range(r)]
    return cert.tau_base_mod,cert.tau_base_mod*det_mod(mat,p)%p,cert


def weighted_exact_counts(a:int,b:int,modifications:list[tuple[int,int,int]],min_prime:int=2**29):
    n=a*b
    if n==1:return {'base':1,'modified':1,'primes':[],'bound':1}
    E={e:1 for e in grid_edges(a,b)}
    for x,y,w in modifications:
        if not 0<=x<n or not 0<=y<n or x==y:raise ValueError('bad endpoints')
        e=tuple(sorted((x,y)))
        E[e]=E.get(e,0)+w
    if any(w<0 for w in E.values()):raise ValueError('negative final weights')
    D=[0]*n
    for (x,y),w in E.items():D[x]+=w;D[y]+=w
    # Hadamard bound for a positive semidefinite reduced Laplacian.
    B=max(4**(n-1),prod(D[:-1]))
    q=lcm(4*a,4*b)
    base,mod,M=0,0,1;primes=[];skipped=0;residues=[]
    for p in primes_with_roots(q,min_prime):
        v=weighted_prime_certificate(a,b,modifications,p)
        if v is None:skipped+=1;continue
        r0,r1,_=v
        base,N=crt_pair(base,M,r0,p)
        mod,M=crt_pair(mod,M,r1,p)
        assert M==N
        primes.append(p)
        residues.append([r0,r1])
        if M>B:
            assert 0<=base<=B and 0<=mod<=B
            return {'base':base,'modified':mod,'primes':primes,'residues':residues,'CRT_modulus':M,'bound':B,'skipped':skipped,
                    'modifications':[[u,v,w] for u,v,w in modifications], 'a':a,'b':b}

# Terminal-source acquisition using exact effective-resistance polarization.
# The graph interior need not be inspected after the signature is acquired.
from fractions import Fraction


def learn_terminal_signature(terminals, baseline, single_addition):
    """Recover the entire terminal Gram response from single-edge observations.

    single_addition(u,v) must report the exact tree count with one additional
    unit edge between distinct terminals u,v. The original graph is connected.
    """
    terminals=tuple(terminals)
    if not terminals or len(set(terminals))!=len(terminals):
        raise ValueError('terminals must be a nonempty set of distinct nodes')
    if not isinstance(baseline,int) or baseline<=0:
        raise ValueError('positive baseline integer tree count required')
    resistance={(v,v):Fraction(0) for v in terminals}
    for i,u in enumerate(terminals):
        for v in terminals[i+1:]:
            count=single_addition(u,v)
            if not isinstance(count,int) or count<=baseline:
                raise ValueError('single-edge count must strictly exceed baseline')
            resistance[u,v]=resistance[v,u]=Fraction(count-baseline,baseline)
    anchor=terminals[0]
    rest=terminals[1:]
    gram=tuple(tuple(
        (resistance[anchor,u]+resistance[anchor,v]-resistance[u,v])/2
        for v in rest) for u in rest)
    return {'terminals':terminals,'baseline':baseline,'resistances':resistance,
            'gram':gram,'query_count':1+len(terminals)*(len(terminals)-1)//2}


def determinant_fraction(rows):
    """Exact fraction determinant, including its empty-matrix case."""
    a=[list(map(Fraction,row)) for row in rows]
    n=len(a)
    if any(len(row)!=n for row in a):
        raise ValueError('square matrix required')
    out=Fraction(1)
    for j in range(n):
        pivot=next((i for i in range(j,n) if a[i][j]),None)
        if pivot is None:
            return Fraction(0)
        if pivot!=j:
            a[j],a[pivot]=a[pivot],a[j]
            out=-out
        val=a[j][j]
        out*=val
        for i in range(j+1,n):
            ratio=a[i][j]/val
            for k in range(j+1,n):
                a[i][k]-=ratio*a[j][k]
            a[i][j]=0
    return out


def predict_from_terminal_signature(signature, changes):
    """Exact tree count under integer terminal-only signed conductance edits.

    changes is a sequence (u,v,w) added to the original graph, including
    w=-1 for deleting an original unit edge. This fixed-reference chart
    remains defined through intermediate disconnected graphs.
    """
    terminals=signature['terminals']
    gram=signature['gram']
    baseline=signature['baseline']
    others=terminals[1:]
    positions={u:i for i,u in enumerate(others)}
    d=len(others)
    D=[[0]*d for _ in range(d)]
    for u,v,w in changes:
        if u not in terminals or v not in terminals or u==v or not isinstance(w,int):
            raise ValueError('nonloop integer changes on named terminals only')
        c=[0]*d
        if u in positions:
            c[positions[u]]+=1
        if v in positions:
            c[positions[v]]-=1
        for i in range(d):
            for j in range(d):
                D[i][j]+=w*c[i]*c[j]
    compressed=[[Fraction(i==j)+sum(gram[i][k]*D[k][j] for k in range(d))
                 for j in range(d)] for i in range(d)]
    count=baseline*determinant_fraction(compressed)
    if count.denominator!=1:
        raise ArithmeticError(f'inconsistent terminal data: {count}')
    return int(count)
