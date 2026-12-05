"""Exact finite comparisons, physical replay and arithmetic separator stress."""
from itertools import product,combinations_with_replacement
from random import Random
from math import prod
from causal_families import Family,Residuals,solve
from joint_core import ID,norm,relations,values,small_domain,decide
from test_joint_core import brute


def outputs(a,b,L):
    # Independent literal operations, not the acquisition enumerator.
    out={a+b,a*b,a-b,b-a}
    if a%b==0:out.add(a//b)
    if b%a==0:out.add(b//a)
    return {v for v in out if 1<=v<=L}


def literal_closure(B,V,L):
    R=set(B)
    while True:
        S=R|{v for a,b in product(R,repeat=2) for v in outputs(a,b,L)&V}
        if S==R:return R
        R=S


def replay(B,T,H,L,g):
    R=set(B)
    for v,(op,a,b) in g.items():
        assert a in R and b in R and v not in R
        if op=='+':z=a+b
        elif op=='-':z=a-b
        elif op=='*':z=a*b
        elif op=='/' and a%b==0:z=a//b
        else:raise AssertionError('invalid exact division')
        assert v==z and 1<=v<=L;R.add(v)
    assert set(T)|set(H)<=R


def diagrams():
    rng=Random(1207);checks=seps=0
    for _ in range(150):
        r=rng.randint(1,4);domains=[set(rng.sample(range(1,7),rng.randint(1,4))) for i in range(r)]
        D=Residuals(r);fs=[];worlds=list(product(*(sorted(d) for d in domains)))
        for j in range(rng.randint(1,5)):
            f=0
            for k in range(rng.randint(0,8)):
                u=1
                for i in rng.sample(range(r),rng.randint(0,r)):
                    u=D.both(u,D.atom(i,rng.randint(1,6)))
                f=D.either(f,u)
            fs.append(f)
        g=1
        for f in fs:g=D.both(g,f)
        want=[x for x in worlds if all(D.eval(f,x) for f in fs)]
        x,st=D.solve_factors(fs,domains);assert (x is not None)==bool(want)
        if x is not None:assert x in want
        f=D.finite(g,domains);assert D.count(f,domains)==len(want)
        for i in range(r):
            u=D.exists(f,i,domains)
            for x in worlds:
                assert D.eval(u,x)==any(D.eval(f,x[:i]+(v,)+x[i+1:]) for v in domains[i])
                checks+=1
        for k in range(r+1):
            states=D.boundary(f,domains,k)
            # Independently enumerate actual prefix response rows.
            tails=list(product(*(sorted(d) for d in domains[k:])))
            rows={}
            for p in product(*(sorted(d) for d in domains[:k])):
                row=tuple(D.eval(g,p+s) for s in tails);rows[row]=rows.get(row,0)+1
            got={tuple(D.eval(g,rep+s) for s in tails):n for n,rep in states.values()}
            assert got==rows and len(got)==len(states)
            for a,b in combinations_with_replacement(states,2):
                sep=D.separator(a,b,domains,k)
                assert (sep is not None)==(a!=b)
                if sep is not None:
                    pa=states[a][1];pb=states[b][1]
                    assert D.eval(g,pa+sep)!=D.eval(g,pb+sep);seps+=1
    print('PASS',checks,'existential abstraction comparisons;',seps,'actual residual separators; 150 finite receiver quotients',flush=True)


def compare_charts():
    rng=Random(1607);checks=total=collisions=0;hist={}
    for _ in range(240):
        L=rng.randint(4,12);r=rng.randint(1,4)
        B=set(rng.sample(range(1,L+1),rng.randint(1,min(3,L))))
        T=set(rng.sample(range(1,L+1),rng.randint(1,min(3,L))))-B
        F=set(rng.sample(sorted(set(range(1,L+1))-B-T),min(rng.randrange(2),L-len(B|T))))
        C=tuple(tuple(sorted({ID,*[rng.choice(relations(rng.randint(1,L))) for _ in range(rng.randrange(2))]})) for _ in range(r))
        K=B|T|F;want={}
        # Enumerate legal roots and every complete assignment independently.
        banks=[{x:H for x in range(1,L+1) if (H:=values(c,x,L)) is not None and not H&K} for c in C]
        for xs in product(*banks):
            hs=[d[x] for d,x in zip(banks,xs)];H=set().union(*hs)
            if len(H)!=sum(map(len,hs)):continue
            if K|H<=literal_closure(B,K|H,L):want[xs]=H
        status,got,s=solve(B,T,F,L,C,seconds=5,work=10000000,all_placements=True)
        assert status!='UNKNOWN' and set(got)==set(want),(B,T,F,C,L,got,want,s)
        for xs,g in got.items():replay(B,T,F|want[xs],L,g)
        # Actual solver uses factor contraction, rather than enumerating
        # the accepting placements. Test its separate decision/lift path.
        status,g,s=solve(B,T,F,L,C,seconds=5,work=10000000)
        assert status==('YES' if want else 'NO'),(B,T,F,C,L,status,want,s)
        for xs,trace in g.items():assert xs in want;replay(B,T,F|want[xs],L,trace)
        checks+=1;total+=len(want);collisions+=s['collision_clauses'];hist[r]=hist.get(r,0)+1
    print('PASS',checks,'complete chart comparisons and factor decisions;',total,'attained placements;',collisions,'lazy collision clauses;',hist,flush=True)


def stress():
    # Eight independently bounded fractional-linear components. Every
    # helper label has a legal direct recipe from B; four required targets
    # impose genuine cross-component sum incidences. The grammar is NOT
    # supplied to the solver; independently inspect every numeric recipe.
    r=8;w=6;L=10**18;A=31;C=[];H=set();rng=Random(1205);lo=[]
    for i in range(r):
        a=rng.randrange(10**12,10**13);lo.append(a);hi=a+w;k=1000*10**i
        c=(ID,norm(k,-k*a,0,1),norm(100,L-100*hi-i,0,1))
        I=small_domain(c,L);assert I==tuple(range(a+1,a+w+1))
        U=set().union(*(values(c,x,L) for x in I));assert len(U)==3*w and not U&H
        H|=U;C.append(c)
    B={A}|{v-A for v in H};assert not B&H
    T={lo[i]+lo[i+1]+w+1 for i in range(0,r,2)};assert not T&B and not T&H
    V=B|T|H;recipes={t:set() for t in T}
    for a,b in combinations_with_replacement(sorted(V),2):
        for t in outputs(a,b,L)&T-{a,b}:recipes[t].add((a,b))
    for i in range(0,r,2):
        t=lo[i]+lo[i+1]+w+1
        expected={tuple(sorted([lo[i]+j,lo[i+1]+w+1-j])) for j in range(1,w+1)}
        assert recipes[t]==expected and all(a+b==t for a,b in expected)
    reports=[]
    for order in [list(range(r)),list(range(0,r,2))+list(range(1,r,2))]:
        f=Family(B,T,[],L,[C[i] for i in order],seconds=10,work=5000000,node_cap=100000)
        got=f.run();stat=f.stats();assert got and stat['potential_worlds']==w**r
        assert stat['peak_interface']==1
        for xs,g in got.items():
            hs=set().union(*(values(C[i],x,L) for i,x in zip(order,xs)))
            assert len(g)==len(T)+len(hs)==28;replay(B,T,hs,L,g)
        # Since all helpers attain directly and every target's only recipes
        # were checked, the final receiver is exactly a product of four
        # complement relations. No whole-puzzle optimum claim follows.
        Q=f.dd.finite(f.receiver(),f.domains);count=f.dd.count(Q,f.domains)
        widths=[len(f.dd.boundary(Q,f.domains,k)) for k in range(r+1)]
        assert count==w**(r//2)
        reports.append(dict(order=order,feasible=count,receiver_widths=widths,
                            receiver_DAG_nodes=len(f.dd.live([Q])),**stat))
    assert reports[0]['receiver_widths'][4]==2 and reports[1]['receiver_widths'][4]==w**4
    print('PASS 8-component arithmetic factorization',reports,flush=True)


def source_and_caps():
    B=[10];T=[6,9,11,13];L=13
    assert decide(B,T,L,2)[0]=='NO'
    status,g,s=decide(B,T,L,3)
    assert status=='YES' and len(g)==7 and s['family_witnesses']==1
    replay(B,T,set(g)-set(T),L,g)
    # Three-helper interaction test with lazy (large) root domains.
    status,models,st=solve([2,3],[143],[],1430,[(ID,)]*3,work=1000000)
    assert status=='YES' and len(next(iter(models.values())))==4
    assert st['potential_worlds']>10**7 and st['models']==1
    print('PASS actual scored_0883 seven-write optimum and lazy root acquisition',s,st,flush=True)
    assert solve([2,3],[143],[],1430,[(ID,)]*3,work=1)[0]=='UNKNOWN'
    # Global route still agrees on capped family fallback (no false NO).
    rng=Random(2107);calls=0
    for _ in range(180):
        L=rng.randint(5,14);B=rng.sample(range(1,L+1),rng.randint(1,3));T=rng.sample(range(1,L+1),rng.randint(1,4));h=rng.randrange(5)
        want=brute(B,T,L,h);status,g,s=decide(B,T,L,h,seconds=3,work=5000000)
        assert status==('NO' if want is None else 'YES'),(B,T,L,h,status,want,s)
        if g is not None:assert len(g)==want;replay(B,T,set(g)-set(T),L,g)
        calls+=s['family_calls']
    print('PASS 180 integrated unrestricted helper-budget comparisons;',calls,'family queries',flush=True)


if __name__=='__main__':
    diagrams();compare_charts();stress();source_and_caps()
