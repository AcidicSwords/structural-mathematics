"""Independent graph-colouring oracle and actual public-template replay."""
import sys
from itertools import product,combinations
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from color_boundary import (graph,from_mask,pair_mask,valid,two_list,solve,representatives,
    bounded_reference,compile_template,run_template,wellformed,lean_rules)


def oracle(a, palettes=None):
    n=len(a);c=[-1]*n
    L=[tuple(range(3))]*n if palettes is None else palettes
    order=sorted(range(n),key=lambda v:(len(L[v]),-a[v].bit_count(),v))
    def go(i):
        if i==n:return tuple(c)
        v=order[i]
        for x in L[v]:
            if all(c[u]!=x for u in range(n) if a[v]>>u&1):
                c[v]=x;z=go(i+1)
                if z is not None:return z
        c[v]=-1
        return None
    return go(0)


def cut_mim(a,t):
    E=[(u,v) for u in range(t) for v in range(t,len(a)) if a[u]>>v&1]
    best=0
    for k in range(1,min(t,len(a)-t)+1):
        if any(all(u!=x and v!=y and not(a[u]>>y&1) and not(a[x]>>v&1)
                   for (u,v),(x,y) in combinations(S,2)) for S in combinations(E,k)):
            best=k
    return best


def run():
    checks=0;yes=0;removed=0
    for n in range(6):
        for m in range(1<<(n*(n-1)//2)):
            a=from_mask(n,m);want=oracle(a) is not None
            for prune,finish in ((False,False),(True,False),(True,True)):
                R=solve(a,prune=prune,finish=finish)
                assert (R['status']=='SAT')==want,(n,m,R)
                if want:assert valid(a,R['witness'])
                removed+=R['dominated'];checks+=1
            yes+=want
    print('all graphs through 5 vertices',dict(solver_comparisons=checks,colourable_graphs=yes,dominated_states=removed),flush=True)
    checks=0
    palettes=tuple((i,) for i in range(3))+tuple(combinations(range(3),2))
    for m in range(64):
        a=from_mask(4,m)
        for P in product(palettes,repeat=4):
            U=tuple(sum(1<<j for j,L in enumerate(P) if c not in L) for c in range(3))
            x=two_list(a,0,U);want=oracle(a,P)
            assert (x is None)==(want is None),(m,P,x,want)
            if x is not None:assert valid(a,x) and all(c in L for c,L in zip(x,P))
            checks+=1
    assert two_list(graph(1,[]),0,(1,1,1)) is None
    print('two-list exact comparisons',checks,flush=True)
    checks=0;promises=0;rounds=0;declines=0
    r,L=compile_template(1)
    assert wellformed(r,L)
    for n in range(1,5):
        for m in range(1<<(n*(n-1)//2)):
            a=from_mask(n,m);expect=bounded_reference(a,1)
            got,t=run_template(n,m,r,L);assert got==expect,(n,m,got,expect)
            want=oracle(a) is not None
            assert not got or want
            W=max(cut_mim(a,t) for t in range(n+1))
            if W<=1:assert got==want;promises+=1
            if want and not got:declines+=1
            checks+=1;rounds=max(rounds,t)
    print('actual public grammar',dict(registers=r,rules=len(L),graphs=checks,width_one_promises=promises,max_rounds=rounds,declines=declines),flush=True)
    for b in (2,3):
        r1,L1=compile_template(b);assert wellformed(r1,L1)
        for n in (1,2):
            if n**r1>1<<22:continue
            for m in range(1<<(n*(n-1)//2)):
                assert run_template(n,m,r1,L1)[0]==(oracle(from_mask(n,m)) is not None)
        print('larger template',dict(b=b,registers=r1,rules=len(L1)),flush=True)
    checks=0
    for n in range(1,6):
        for m in range(1<<(n*(n-1)//2)):
            a=from_mask(n,m)
            for t in range(n+1):
                F=((1<<n)-1)^((1<<t)-1);largest=0
                for s in range(1<<t):
                    X=[i for i in range(t) if s>>i&1];U=0
                    for i in X:U|=a[i]&F
                    best=0
                    for k in range(len(X)+1):
                        found=False
                        for S in combinations(X,k):
                            V=0
                            for i in S:V|=a[i]&F
                            if V==U:found=True;break
                        if found:best=k;break
                    largest=max(largest,best)
                assert largest==cut_mim(a,t);checks+=1
    print('induced matching / minimum subfamily law',checks,flush=True)
    m=32;a=graph(2*m,[(i,m+j) for i in range(m) for j in range(i+1)])
    R=solve(a);assert R['status']=='SAT' and valid(a,R['witness']) and R['peak']==1 and R['stop']==m
    assert bounded_reference(a,1)
    print('dense chain',dict(vertices=2*m,edges=sum(x.bit_count() for x in a)//2,middle_rank=m,**{k:v for k,v in R.items() if k!='witness'}),flush=True)
    m=30;a=graph(2*m+1,[(0,i) for i in range(1,2*m+1)]+[(i,m+i) for i in range(1,m+1)])
    R=solve(a);assert R['status']=='SAT' and R['stop']==1 and R['peak']==1
    assert bounded_reference(a,1)
    print('dominating prefix',dict(vertices=len(a),late_identity_cut_rank=m,**{k:v for k,v in R.items() if k!='witness'}),flush=True)
    a=graph(5,[(0,i) for i in range(1,5)]+[(1,2),(2,3),(1,3)])
    assert solve(a)['status']=='UNSAT' and not bounded_reference(a,1)
    assert solve(graph(2,[(0,1)]),cap=0)['status']=='UNRESOLVED'
    a=graph(8,[(i,4+i) for i in range(4)])
    assert not bounded_reference(a,1) and solve(a)['status']=='SAT'
    a=graph(8,[(i,i+1) for i in range(0,8,2)])
    assert bounded_reference(a,1)
    print('all exact tests passed',flush=True)

if __name__=='__main__':run()
