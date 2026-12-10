"""Partially missing quadratic equations. Use a supplied and checked block frame.
The singleton frame is always available. Python integers encode binary vectors.
"""
from verifier import (act, basis, dot, dual, evaluate, mix, mul, null, prs, red,
                      units, wedge)
from adaptive import affine
from random import Random
import json


def solve_missing(Q,n,parts):
    B=dual(sum(parts,[]))
    label=[i for i,g in enumerate(parts) for v in g]
    ds=basis(Q)
    U=[f>>(n+1) for i,f in ds.items() if i>n]
    span=basis(wedge(B[i],B[j],n) for i,j in prs(n) if label[i]!=label[j])
    if any(red(span,q) for q in U):
        raise ValueError("within-part polar restriction")
    # Acquire linear combinations of neighbors, including those invisible
    # to tests on one other axis at a time.
    K=null(U,len(prs(n)))
    chart=[]
    c=0
    singles=all(len(g)==1 for g in parts)
    for i,u in enumerate(B):
        ext=[v for j,v in enumerate(B) if label[i]!=label[j]]
        constraints=[sum(dot(z,wedge(u,v,n))<<j for j,v in enumerate(ext)) for z in K]
        neighbors=[act(ext,y) for y in null(constraints,len(ext))]
        c=max(c,len(ext)-len(neighbors))
        rows=[(v,red(ds,mul(u,v,n))) for v in neighbors]
        assert all(f>>(n+1)==0 for _,f in rows)
        chart.append(rows)
    loss=max(0,c-1)
    stats=dict(c=c,splits=0,slices=0)
    def terminal(b,S,tag):
        # Enumerate the quotient by the directions contained in the largest part.
        d=len(S)
        proj=[sum(dot(v,x)<<i for i,x in enumerate(S))
              for j,v in enumerate(B) if label[j]!=tag]
        inside=null(proj,d)
        free=[act(S,y) for y in inside]
        outer=[]
        for e in units(d):
            if red(basis(inside+outer),e):
                outer.append(e)
        assert len(outer)<=2*loss
        total=0
        for t in range(1<<len(outer)):
            stats['slices']+=1
            x=b^act(S,act(outer,t))
            rows=[]
            for q in Q:
                k=evaluate(q,x,n)
                rows.append((k<<len(free))+sum((k^evaluate(q,x^v,n))<<j
                                                for j,v in enumerate(free)))
            result=affine(rows,len(free))
            if result is not None:
                total+=1<<len(result[1])
        return total
    def rec(eqs):
        sl=affine(eqs,n)
        if sl is None:
            return 0,0
        b,S=sl
        d=len(S)
        a=[sum(dot(v,x)<<i for i,x in enumerate(S)) for v in B]
        widths=[len(basis(x for j,x in enumerate(a) if label[j]!=k))
                for k in range(len(parts))]
        w=min(widths)
        k=widths.index(w)
        if w<=loss or d<=2*loss:
            return terminal(b,S,k),0
        i=next(j for j,x in enumerate(a) if label[j]!=k and x)
        stats['splits']+=1
        children=[rec(eqs+[B[i]^(t<<n)]+[f^(t*v) for v,f in chart[i]]) for t in [0,1]]
        bank=(d-2*loss)**2*(w-loss)
        assert sum(y for _,y in children)<bank
        return sum(x for x,_ in children),bank
    count,P=rec([f for i,f in ds.items() if i<=n])
    assert stats['splits']<=P
    return dict(count=count,bank=P,singletons=singles,**stats)


def examples():
    rng=Random(3990)
    tested=0
    for sizes in ([1]*6,[3,3],[2,3,3],[4,4]):
        n=sum(sizes)
        for j in range(24):
            B=mix(units(n),rng)
            primal=dual(B)
            label=[i for i,s in enumerate(sizes) for _ in range(s)]
            G=[[x for i,x in enumerate(primal) if label[i]==k] for k in range(len(sizes))]
            R=[mul(B[a],B[b],n)^rng.randrange(1<<(n+1))
               for a,b in prs(n) if label[a]!=label[b]]
            Q=mix(R,rng)[j%4:]
            res=solve_missing(Q,n,G)
            assert res['c']<=j%4
            assert res['count']==sum(all(evaluate(q,x,n)==0 for q in Q) for x in range(1<<n))
            tested+=1
    # Complete bipartite minus a perfect matching.
    data=[]
    for t in [4,8,12]:
        n=2*t
        G=[units(n)[:t],units(n)[t:]]
        Q=[mul(1<<i,1<<(j+t),n) for i in range(t) for j in range(t) if i!=j]
        res=solve_missing(mix(Q,rng),n,G)
        assert res['count']==2**(t+1)-1+t and res['c']==1
        data.append(dict(t=t,**res))
    return dict(small=tested,missing_matching=data)
if __name__=='__main__':
    print(json.dumps(examples(),indent=2))
