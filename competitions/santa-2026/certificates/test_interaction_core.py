"""Independent physical-value BFS comparisons for implicit interaction cores."""
from collections import deque
from itertools import product
from random import Random
from interaction_core import decide, verify, eval_op


def oracle(B,E,L,m):
    B=frozenset(B);E=set(E);root=(B,0);q=deque([(root,0)]);seen={root}
    while q:
        (live,n),d=q.popleft()
        if E<=live:return d
        for a,b,op in product(live,live,'+-*/'):
            # Independent literal arithmetic, not the new inverse generator.
            if op=='+':v=a+b
            elif op=='-':v=a-b
            elif op=='*':v=a*b
            elif a%b==0:v=a//b
            else:continue
            k=n+int(a!=b and a not in B and b not in B)
            if v in live or not 1<=v<=L or k>m:continue
            key=(live|{v},k)
            if key not in seen:seen.add(key);q.append((key,d+1))
    return None


def small():
    rng=Random(1206);checks=0;interaction_witnesses=0;maxstats={}
    for L in range(4,12):
        for _ in range(30):
            B=rng.sample(range(1,L+1),rng.randint(1,min(3,L)))
            E=rng.sample(range(1,L+1),rng.randint(1,min(4,L)))
            lower=len(set(E)-set(B))
            for m in (0,1,2,3):
                optimum=oracle(B,E,L,m)
                caps=({lower,min(L-len(set(B)),lower+2)} if optimum is None else {optimum,max(0,optimum-1)})
                for k in caps:
                    status,g,stats=decide(B,E,L,k,m,seconds=3)
                    expected='YES' if optimum is not None and optimum<=k else 'NO'
                    assert status==expected,(B,E,L,k,m,optimum,status,stats)
                    if g is not None:interaction_witnesses+=int(verify(B,E,L,g,k,m)>0)
                    for v,n in stats.items():
                        if isinstance(n,int):maxstats[v]=max(maxstats.get(v,0),n)
                    checks+=1
    print('PASS',checks,'exact budget decisions,',interaction_witnesses,'interaction witnesses, max',maxstats,flush=True)


def main():
    small()
    status,g,stats=decide([2,3],[11,30],100,4,1)
    print('fixture',status,g,stats)
    status,g,stats=decide([2,3],[11,30],100,4,2,states=1)
    assert status=='UNKNOWN' and g is None


def algebraic_core_tests():
    from fork_equations import roots,ev
    from interaction_core import Budget,cores,pair
    from itertools import combinations
    r=Random(918);checks=0;forced=0
    for _ in range(10000):
        p=[r.randrange(-30,31) for _ in range(r.randrange(1,9))];lo=r.randrange(-20,0);hi=r.randrange(1,60)
        z=roots(p,lo,hi);literal=tuple(x for x in range(lo,hi+1) if ev(p,x)==0)
        assert z==literal or (z is None and len(literal)==hi-lo+1)
    # Huge cubic with an isolated integer root, without factoring its constant.
    from fork_equations import mul
    a=10**14+39;b=10**16+13;c=10**17+9
    assert roots(mul(mul((-a,1),(-b,1)),(-c,1)),1,10**18)==(a,b,c)
    for L in range(5,19):
        for _ in range(8):
            B=frozenset(r.sample(range(1,L+1),r.randint(1,3)))
            E=frozenset(r.sample(range(1,L+1),r.randint(1,3)))-B
            if not E:continue
            budget=Budget(500000,10,5000000);got=cores(B,E,L,3,1,budget)
            # Independent enumeration of all *relaxed* prefixes with at
            # most three helpers, using the actual literal unary grammar.
            H=B|E;layer={H};reachable={H}
            for k in range(3):
                nxt=set()
                for live in layer:
                    for a,b,op in product(live,live,'+-*/'):
                        if len({a,b}-B)>1:continue
                        v=eval_op(op,a,b,L)
                        if v is not None and v not in live:nxt.add(live|{v})
                reachable|=nxt;layer=nxt
            for live in reachable:
                for a,b in combinations(sorted(live-B),2):
                    for v,rr in pair(a,b,L):
                        if v in E:
                            assert (v,a,b) in got,(B,E,L,v,a,b)
                            checks+=1
            forced+=budget.fork_candidates
    # This target needs a genuine interaction at the four-write optimum.
    # All valid values up to 1430 are allowed; no incumbent dictionary.
    status,g,stats=decide([2,3],[143],1430,4,1,seconds=10)
    assert status=='YES' and len(g)==4 and stats['fork_equations'] and stats['fork_candidates']
    assert decide([2,3],[143],1430,4,0)[0]=='NO'
    assert decide([2,3],[143],1430,3,3)[0]=='NO'
    print('PASS 10,000 root tests;',checks,'relaxed three-helper core incidences;',forced,'algebraically acquired non-entry cores; forced 143',g,stats,flush=True)

def scored():
    # Official row fields retained in CUT_INTERFACES.md (scored_0676/0883).
    # Independent physical lowering requires only one distinct register
    # for each value here, at most eight; no recomputation is necessary.
    for name,B,E,L,k in [('scored_0676',[11],[3,4,6,7],14,6),
                         ('scored_0883',[10],[6,9,11,13],13,7)]:
        assert decide(B,E,L,k-1,k-1)[0]=='NO'
        assert decide(B,E,L,k,0)[0]=='NO'
        status,g,stats=decide(B,E,L,k,1)
        assert status=='YES' and len(g)==k and verify(B,E,L,g,k,1)==1
        regs=list(B);steps=[]
        for v,(op,a,b) in g.items():
            steps.append((op,regs.index(a),regs.index(b),len(regs)))
            regs.append(v)
        slots=list(B)+[None]*(48-len(B));seen=set(B)
        for op,i,j,d in steps:
            v=eval_op(op,slots[i],slots[j],L);assert v is not None
            slots[d]=v;seen.add(v)
        assert set(E)<=seen
        print(name,'optimum',k,'necessary interaction 1',g,stats,flush=True)


if __name__=='__main__':
    main();algebraic_core_tests();scored()
    assert decide([6],[4,5,1,6,3],6,4,1)[0]=='NO'
    status,g,stats=decide([6],[4,5,1,6,3],6,4,2)
    assert status=='YES' and verify({6},{1,3,4,5},6,g,4,2)==2
    # Exercise the existing portfolio return-cut entry point with binary
    # interaction acquisition enabled, rather than a second optimizer.
    from return_tree import exchange
    B=[11];T=[3,4,6,7]
    old={1:('/',11,11),2:('+',1,1),4:('*',2,2),7:('-',11,4),8:('+',4,4),3:('-',11,8),6:('+',3,3)}
    out,stats=exchange(B,T,14,old,cut_cap=20,helper_cap=2,seconds=10,merge_cap=1)
    assert out and len(out[0])==6,(out,stats)
    print('PASS two-interaction necessity and integrated return-cut exchange',stats)
