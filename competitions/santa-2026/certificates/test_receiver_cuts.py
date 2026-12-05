"""Independent finite receiver tests, unacquired-bank checks and price controls."""
from itertools import product,combinations_with_replacement
from random import Random
from time import monotonic
from joint_core import ID,norm,relations,values,small_domain
from receiver_cuts import ReceiverCuts,solve,partners
from causal_families import Family
from test_causal_families import literal_closure,outputs,replay


def inverse_tests():
    checked=0
    for L in (7,13,24):
        for t,a in product(range(1,L+1),repeat=2):
            if t==a:continue
            assert set(partners(t,a,L))=={b for b in range(1,L+1) if t!=b and t in outputs(a,b,L)}
            checked+=1
    print('PASS',checked,'inverse partner comparisons',flush=True)


def charts():
    rng=Random(837);cases=total=cuts=0
    for _ in range(160):
        L=rng.randint(4,10);r=rng.randint(1,4)
        B=set(rng.sample(range(1,L+1),rng.randint(1,min(3,L))))
        T=set(rng.sample(range(1,L+1),rng.randint(1,min(3,L))))-B
        F=set(rng.sample(sorted(set(range(1,L+1))-B-T),min(rng.randrange(2),L-len(B|T))))
        K=B|T|F
        C=tuple(tuple(sorted({ID,*[rng.choice(relations(rng.randint(1,L))) for _ in range(rng.randrange(2))]})) for _ in range(r))
        banks=[{x:H for x in range(1,L+1) if (H:=values(c,x,L)) is not None and not H&K} for c in C];want={}
        for xs in product(*banks):
            hs=[d[x] for d,x in zip(banks,xs)];H=set().union(*hs)
            if len(H)==sum(map(len,hs)) and K|H<=literal_closure(B,K|H,L):want[xs]=H
        for force in (False,True):
            status,got,s=solve(B,T,F,L,C,seconds=8,work=20000000,all_placements=True,force_lazy=force)
            assert status!='UNKNOWN' and set(got)==set(want),(B,T,F,C,L,force,status,len(got),len(want),s)
            for xs,g in got.items():replay(B,T,F|want[xs],L,g)
            status,g,s=solve(B,T,F,L,C,seconds=8,work=20000000,force_lazy=force)
            assert status==('YES' if want else 'NO'),(B,T,F,C,L,force,status,s)
            for xs,g0 in g.items():assert xs in want;replay(B,T,F|want[xs],L,g0)
            cuts+=s['label_cuts']+s['numeric_cuts']
        cases+=1;total+=len(want)
    print('PASS',cases,'finite and initially-unacquired chart comparisons;',total,'attained placements per route;',cuts,'decision cuts',flush=True)


def label_cut_checks():
    rng=Random(108);n=0;abstract=0
    for _ in range(80):
        L=rng.randint(5,14);B={rng.randint(1,L)};T={rng.randint(1,L)}-B;F=set()
        C=tuple(tuple(sorted({ID,*[rng.choice(relations(rng.randint(1,L))) for _ in range(rng.randrange(2))]})) for _ in range(rng.randint(1,3)))
        s=ReceiverCuts(B,T,F,L,C,seconds=5,work=1000000)
        domains=s.domains();not_starts=set(range(len(s.labels)))-{s.fixed_ids[v] for v in B}
        for j in range(4):
            if not not_starts:break
            U=set(rng.sample(sorted(not_starts),rng.randint(1,len(not_starts))));q=s.label_factor(U)
            for xs in product(*domains):
                vs=s.concrete_values(xs);V=set(vs)
                if len(V)!=len(vs):continue
                inside={v for k,v in enumerate(vs) if k not in U};outside={v for k,v in enumerate(vs) if k in U}
                want=any(outputs(a,b,L)&outside for a,b in product(inside,repeat=2))
                assert s.dd.eval(q,xs)==want,(B,T,C,L,U,xs,want)
                n+=1
        # Check every actual root tuple against the optimistic bank abstraction.
        s=ReceiverCuts(B,T,F,L,C,seconds=5,work=1000000,force_lazy=True)
        s.seed_lazy();actual=[{x:H for x in range(1,L+1) if (H:=values(c,x,L)) is not None and not H&s.K} for c in C]
        for i,bb in enumerate(actual):
            for x in bb:
                if rng.randrange(3)==0:s.add_root(i,x)
        ff=s.target_factors()
        for xs in product(*actual):
            H=set().union(*(d[x] for d,x in zip(actual,xs)))
            if len(H)!=sum(len(c) for c in C):continue
            ax=tuple(x if x in d else 0 for d,x in zip(s.banks,xs));V=s.K|H
            for (t,_,_),f in zip(s.dynamic_targets,ff):
                want=any(t in outputs(a,b,L) for a,b in product(V-{t},repeat=2))
                assert not want or s.dd.eval(f,ax)
                if all(ax):assert s.dd.eval(f,ax)==want
                abstract+=1
    print('PASS',n,'literal label-cut truth comparisons;',abstract,'actual-to-abstract target-factor comparisons',flush=True)


def stress():
    r=8;w=6;L=10**18;A=31;C=[];H=set();rng=Random(1205);lo=[]
    for i in range(r):
        a=rng.randrange(10**12,10**13);lo.append(a);hi=a+w;k=1000*10**i
        c=(ID,norm(k,-k*a,0,1),norm(100,L-100*hi-i,0,1))
        I=small_domain(c,L);assert I==tuple(range(a+1,a+w+1))
        U=set().union(*(values(c,x,L) for x in I));assert len(U)==3*w and not U&H
        H|=U;C.append(c)
    B={A}|{v-A for v in H};T={lo[i]+lo[i+1]+w+1 for i in range(0,r,2)}
    reports=[]
    for order in (list(range(r)),list(range(0,r,2))+list(range(1,r,2))):
        Cs=[C[i] for i in order]
        f=Family(B,T,[],L,Cs,seconds=10,work=5000000);old=f.run();prior=f.stats()
        s=ReceiverCuts(B,T,[],L,Cs,seconds=10,work=5000000);new=s.run();now=s.stats()
        assert old and new and len(next(iter(new.values())))==28
        assert now['first_write_cuts']==4 and now['replays']==1 and now['peak_interface']==1
        assert now['inverse_probes']<prior['pairs'] and now['work']<prior['work']
        for xs,g in new.items():replay(B,T,set().union(*(values(c,x,L) for c,x in zip(Cs,xs))),L,g)
        reports.append(dict(prior=prior,new=now))
    print('PASS receiver-directed eight-component stress',reports,flush=True)


def lazy_and_scored():
    B=[2,3];T=[143];L=1430;C=[(ID,)]*3
    status,g,s=solve(B,T,[],L,C,seconds=10,work=2000000)
    assert status=='YES' and len(next(iter(g.values())))==4
    assert s['potential_worlds']<1000000 and s['dynamic_targets']==1
    for xs,g0 in g.items():replay(B,T,set(xs),L,g0)
    print('PASS unacquired root banks, actual 143 witness',s,flush=True)
    assert solve(B,T,[],L,C,seconds=2,work=1)[0]=='UNKNOWN'
    for B,T,L,k in [([11],[3,4,6,7],14,6),([10],[6,9,11,13],13,7)]:
        h=k-len(set(T)-set(B));assert solve(B,T,[],L,[(ID,)]*(h-1))[0]=='NO'
        status,g,s=solve(B,T,[],L,[(ID,)]*h)
        assert status=='YES' and len(next(iter(g.values())))==k
        for xs,g0 in g.items():replay(B,T,set(xs),L,g0)
        print('PASS scored optimum',B,T,k,s,flush=True)

if __name__=='__main__':inverse_tests();charts();label_cut_checks();stress();lazy_and_scored()
