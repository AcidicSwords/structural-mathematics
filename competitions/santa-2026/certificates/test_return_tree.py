from itertools import combinations,product
from random import Random
from return_tree import solve,eval_op,Limit


def oracle(base,exits,L):
    B=set(base);T=set(exits)-B;H=set(range(1,L+1))-B-T
    for k in range(len(H)+1):
        for hs in combinations(H,k):
            allowed=B|T|set(hs);live=B.copy()
            while True:
                new=live|{v for a,b,op in product(live,live,'+-*/')
                           if len({a,b}-B)<=1 and (v:=eval_op(op,a,b,L)) in allowed}
                if new==live:break
                live=new
            if T<=live:return len(T)+k
    return None


def run():
    rng=Random(1205);n=0
    for L in range(3,13):
        for _ in range(30):
            B=rng.sample(range(1,L+1),rng.randint(1,min(4,L)))
            E=rng.sample(range(1,L+1),rng.randint(1,min(4,L)))
            want=oracle(B,E,L);t=len(set(E)-set(B))
            for h in range(min(4,L-t-len(B))+1):
                g,stats=solve(B,E,L,h)
                assert (None if g is None else len(g))==(want if want is not None and want<=t+h else None),(B,E,L,h,want,g,stats)
                n+=1
    # Real scored 0711's source and six targets, independently checked by
    # Hansen0223/Santa_2026's collaboration/puzzle-0711/verification.json.
    g,stats=solve({2,3,7},{13,17},100,1)
    assert len(g)==3
    print('PASS',n,'exact bounded unary tree comparisons; shared fixture',g)

def merge_oracle(base,exits,L):
    from collections import deque
    B=frozenset(base);T=set(exits);root=(B,0);q=deque([(root,0)]);seen={root}
    while q:
        (live,n),d=q.popleft()
        if T<=live:return d
        for a,b,op in product(live,live,'+-*/'):
            v=eval_op(op,a,b,L)
            m=n+int(len({a,b}-B)==2)
            if v is None or v in live or m>1:continue
            key=(live|{v},m)
            if key not in seen:seen.add(key);q.append((key,d+1))
    return None


def merge_tests():
    from return_tree import one_merge
    rng=Random(703);n=0
    for L in range(3,10):
        for _ in range(15):
            B=rng.sample(range(1,L+1),rng.randint(1,min(3,L)))
            E=rng.sample(range(1,L+1),rng.randint(1,min(3,L)))
            want=merge_oracle(B,E,L)
            g,stat=one_merge(B,E,L,range(1,L+1),L)
            assert (None if g is None else len(g))==want,(B,E,L,want,g,stat)
            n+=1
    print('PASS',n,'independent one-merge optimum comparisons')


def retained_boundary():
    # Numerical boundary and 29-write parent in Hansen0223/Santa_2026,
    # collaboration/exact-boundary/case.json, blob a4ac6c24105545f4c0a8de6d57b2c7b6f863ecd2.
    # The alternative is acquired without the previously published new helpers.
    from implicit_boundary import closure
    S=[6,29];L=128402229799
    T=[1,2,3,5,8,15,17,32,34,52,59,75,116,232,354,357,378,884,1238,3332,3364,7065,8303,22639,22656]
    H=[7,23,64,361]
    live,old,_=closure(S,T,H,L);assert set(T)<=live and len(old)==29
    from return_tree import exchange
    found,search_stats=exchange(S,T,L,old,cut_cap=20,helper_cap=2,seconds=30)
    assert found and len(found[0])==28,(search_stats,found)
    g=found[0]
    U=set(H)-set(g);new=set(g)-set(T)-set(H)
    assert U=={7,23,361} and new=={442,471},(U,new)
    R,_,_=closure(S,T,{64},L)
    g2,stats=solve(R,set(T)-R,L,2,time_cap=10)
    assert len(g2)==5
    assert set(g2)-set(T)=={442,471}
    # Each value fits in its own register (30 total).
    registers=list(S);program=[]
    for v,(op,a,b) in g.items():
        i,j=registers.index(a),registers.index(b)
        assert eval_op(op,registers[i],registers[j],L)==v
        program.append([op,i,j,len(registers)]);registers.append(v)
    assert len(registers)<=48 and set(T)<=set(registers)
    print('scored_0649 actual boundary: 29 ->',len(program),'omitted',sorted(U),'new helpers',sorted(new),'return',g2,'statistics',stats,'search',search_stats)
    return g,program


if __name__=='__main__':
    run();merge_tests();retained_boundary()
