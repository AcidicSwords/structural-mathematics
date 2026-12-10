"""Exact counts for mixed quadratics with a complete multipartite polar span.
Requires no individual factorization. Rejecting the presentation is not UNSAT.
"""
from verifier import (act, basis, bits, dot, dual, evaluate, frame, mix, mul, null,
                      prs, red, units, wedge)
from itertools import product
from random import Random
import json


def blocks(U,n):
    """Find the support of the annihilator, splitting off singleton parts."""
    K=null(U,len(prs(n)))
    cols=[]
    for row in K:
        rows=[0]*n
        for k in bits(row):
            i,j=prs(n)[k]
            rows[i]|=1<<j
            rows[j]|=1<<i
        cols.extend(rows)
    support=list(basis(cols).values())
    r=len(support)
    ext=support[:]
    for e in units(n):
        if red(basis(ext),e):
            ext.append(e)
    groups=[]
    if r:
        coords=dual(ext)[:r]
        pull=[sum(dot(z,wedge(coords[i],coords[j],n))<<l
                  for l,(i,j) in enumerate(prs(r))) for z in K]
        polar=null(pull,len(prs(r)))
        if not polar:
            groups=[support]
        else:
            groups=[[act(support,v) for v in G] for G in frame(polar,r)[0]]
    return groups+[[x] for x in ext[r:]]


def affine(eqs,n):
    """Solve a list of Boolean affine equations, returning origin and directions."""
    piv={}
    mask=(1<<n)-1
    for f in eqs:
        assert f>>(n+1)==0
        while f&mask:
            k=(f&mask).bit_length()-1
            if k not in piv:
                piv[k]=f
                break
            f^=piv[k]
        if f==1<<n:
            return None
    def lift(z):
        for i in sorted(piv):
            z|=dot(piv[i],z)<<i
        return z&mask
    return lift(1<<n),[lift(1<<i) for i in range(n) if i not in piv]


def solve(Q,n):
    ds=basis(Q)
    U=[f>>(n+1) for i,f in ds.items() if i>n]
    groups=blocks(U,n)
    B=dual(sum(groups,[]))
    label=[i for i,G in enumerate(groups) for _ in G]
    pairs=[(i,j) for i,j in prs(n) if label[i]!=label[j]]
    if len(pairs)!=len(U):
        raise ValueError('polar dimension')
    tails={}
    for i,j in pairs:
        l=red(ds,mul(B[i],B[j],n))
        if l>>(n+1):
            raise ValueError('missing cross row')
        tails[i,j]=tails[j,i]=l
    # Distinct cross wedges are independent. All extra rows are affine.
    side=[f for i,f in ds.items() if i<=n]
    stats=dict(branches=0,leaves=0,maxdepth=0,affine=0)
    def rec(eqs,depth):
        stats['maxdepth']=max(depth,stats['maxdepth'])
        sl=affine(eqs,n)
        if sl is None:
            stats['leaves']+=1
            return 0,0
        x,S=sl
        d=len(S)
        active=[sum(dot(u,v)<<i for i,v in enumerate(S)) for u in B]
        outside=[len(basis(a for k,a in enumerate(active) if label[k]!=b))
                 for b in range(len(groups))]
        w=min(outside)
        if not w:
            stats['leaves']+=1
            W=[]
            for q in Q:
                c=evaluate(q,x,n)
                W.append((c<<d)+sum((c^evaluate(q,x^v,n))<<j for j,v in enumerate(S)))
            sub=affine(W,d)
            if sub is None:
                return 0,0
            stats['affine']+=1
            y,T=sub
            z=x^act(S,y)
            ds2=[act(S,v) for v in T]
            for v in [0]+ds2+[a^b for j,a in enumerate(ds2) for b in ds2[:j]]:
                assert all(evaluate(q,z^v,n)==0 for q in Q)
            return 1<<len(T),0
        stats['branches']+=1
        big=outside.index(w)
        i=next(j for j,a in enumerate(active) if a and label[j]!=big)
        kids=[]
        for b in (0,1):
            more=[B[i]^(b<<n)]
            more.extend(tails[i,j]^(b*B[j]) for j in range(n) if label[j]!=label[i])
            kids.append(rec(eqs+more,depth+1))
        assert sum(z[1] for z in kids)<d*d*w
        return sum(z[0] for z in kids),d*d*w
    count,bank=rec(side,0)
    assert stats['branches']+1==stats['leaves']<=bank+1
    return dict(count=count,initial=bank,parts=sorted(map(len,groups)),**stats)


def sample(sizes,rng,mode,side=0):
    n=sum(sizes)
    M=mix(units(n),rng)
    label=[b for b,r in enumerate(sizes) for _ in range(r)]
    hidden=rng.randrange(1<<n)
    Q=[]
    for i,j in prs(n):
        if label[i]==label[j]:
            continue
        q=mul(M[i],M[j],n)
        if mode in ('planted','raw'):
            q^=rng.randrange(1<<(n+1))
        if mode=='planted':
            q^=evaluate(q,hidden,n)<<n
        Q.append(q)
    Q.extend(rng.randrange(1<<(n+1)) for _ in range(side))
    return mix(Q+[Q[0]^Q[-1]],rng)


def tests():
    rng=Random(9011)
    small=0
    for sizes in [[1,1],[1,2],[2,2],[1,1,3],[2,3,2],[3,4],[2,1,2,3]]:
        n=sum(sizes)
        for mode in ['raw','planted','plain']:
            for k in range(16):
                Q=sample(sizes,rng,mode,k%4)
                s=solve(Q,n)
                assert s['parts']==sorted(sizes)
                assert s['count']==sum(all(evaluate(q,x,n)==0 for q in Q)
                                       for x in range(1<<n))
                small+=1
    # All affine tails on a two-edge star.
    for a,b in product(range(16),repeat=2):
        Q=[mul(1,2,3)^a,mul(1,4,3)^b]
        assert solve(Q,3)['count']==sum(all(evaluate(q,x,3)==0 for q in Q) for x in range(8))
    large={}
    for mode in ['planted','raw','plain']:
        Q=sample([8,8,8],rng,mode)
        s=large[mode]=solve(Q,24)
        if mode=='plain':assert s['count']==766
        if mode=='planted':assert s['count']>0
    print(json.dumps(dict(small=small,all_star_tails=256,large=large),indent=2))

if __name__=='__main__':
    tests()
