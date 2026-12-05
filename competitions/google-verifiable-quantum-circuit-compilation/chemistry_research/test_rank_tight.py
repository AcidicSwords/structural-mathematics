"""Exact finite atom census and independent dirty-target/phase replay."""
from random import Random
from itertools import product
from joint_banked import factor,outer,plan,eval_plan,emit,mixed_generators
from rank_tight import shared_atom,acquire,extend_tail,mixed_planes
from test_joint_banked import simulate


def main():
    rng=Random(1);ranks=[len(factor(m,3,3)) for m in range(512)]
    atoms=[m for m in range(512) if ranks[m]==2]
    for _ in range(500):
        M=[rng.randrange(512) for _ in range(2+rng.randrange(2))]
        w=shared_atom([factor(m,3,3) for m in M])
        truth=any(all(ranks[m^a]==ranks[m]-2 for m in M) for a in atoms)
        assert bool(w)==truth
        if w:
            h=outer(*w[0],3)^outer(*w[1],3)
            assert ranks[h]==2 and all(ranks[m^h]==ranks[m]-2 for m in M)
    # Exact tail comparison: enumerate every high-factor extension on small
    # two-output tables and compute the best extra last-row rank independently.
    tail_tests=0
    for _ in range(80):
        h,l,o=2,4,2;t=rng.choice((1,2,3));T=[rng.randrange(1<<o) for j in range(h*l+t)]
        pure,M=mixed_planes(T,o,h,l);P=mixed_generators(M,h,l);n=sum(len(f) for f,d in P)
        if n>10:continue
        need=[T[h*l+j]^T[h*l]^T[j]^T[0] for j in range(t)];best=o
        for a in range(1<<n):
            r=need.copy();k=0
            for f,d in P:
                for _,b in f:
                    if a>>k&1:
                        for j in range(t):
                            if b>>j&1:r[j]^=d
                    k+=1
            packed=sum(((r[j]>>i)&1)<<(i*t+j) for i in range(o) for j in range(t))
            best=min(best,len(factor(packed,o,t)))
        q=extend_tail(T,o,h,l,pure,P)
        # The final independent-plane fallback can only improve this exact
        # extension minimum; it changes the fixed complete-bank decomposition.
        assert len(q.products)<=len(P)+best
        assert all(eval_plan(q,j)==v for j,v in enumerate(T));tail_tests+=1
    rng=Random(12);checks=wins=0
    for _ in range(80):
        l=rng.choice((2,4,8));n=rng.randrange(1,l*6+1);m=rng.randrange(1,6);T=[rng.randrange(1<<m) for _ in range(n)]
        old=plan(T,m,l);new=plan(T,m,l,receiver_fiber=True)
        assert len(new.products)<=len(old.products) and len(new.products)<=new.independent_products
        wins+=len(old.products)>len(new.products)
        a=(l-1).bit_length()+(new.banks-1).bit_length();ops,rc=emit(new,range(a),range(a,a+m),range(a+m,128))
        assert sum(x.startswith('CCX ') for x in ops)==rc['paid_CCX']
        for i,v in enumerate(T):
            for z in (0,*(1<<j for j in range(m)),(1<<m)-1):
                assert simulate(ops,i|(z<<a))==i|((z^v)<<a);checks+=1
    print('500 exact atom-census comparisons;',tail_tests,'independent tail extension cases;',checks,'dirty target/phase contexts;',wins,'smaller tables')
    # Competition-shaped synthetic table. No source archive or host score.
    rng=Random(1205);T=[rng.getrandbits(35) for _ in range(1219)];l=32;h=39
    while len(T)<h*l:
        j=len(T)%l;T.append(T[-j]^T[j]^T[0])
    _,M=mixed_planes(T,35,h,l);old=len(mixed_generators(M,h,l));P,R=acquire(M,h,l,pair_cap=128);new=len(P)+len(mixed_generators(R,h,l))
    assert (old,new)==(527,414)
    print('synthetic balanced split mixed products',old,'->',new,'shared terms',len(P))


if __name__=='__main__':main()
