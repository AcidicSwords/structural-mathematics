"""Independent integer, arithmetic and physical checks of acquired chart strata."""
from fractions import Fraction as Q
from itertools import product
from math import gcd
from random import Random
from lattice_fibers import (intersect, integralize, maximal_affine, fixed,
    point_iter, paired_entries, loss_equations, deletion_masks, constant_closure,search)
from coordinate_optimizer import closure, prune, schedule, replay, value, partners, ancestors
from affine_fibers import concrete_recipes
from support_bdd import acquire


def evaluate(rows,z):return tuple(a+sum(x*y for x,y in zip(c,z)) for a,*c in rows)


def belongs(rows,v):
    """Independent rational elimination of the parameter equations."""
    d=len(rows[0])-1;A=[[Q(x) for x in r[1:]]+[Q(y-r[0])] for r,y in zip(rows,v)]
    piv=[];j=0
    for k in range(d):
        q=next((i for i in range(j,len(A)) if A[i][k]),None)
        if q is None:continue
        A[j],A[q]=A[q],A[j];a=A[j][k];A[j]=[v/a for v in A[j]]
        for i in range(len(A)):
            if i!=j:
                a=A[i][k];A[i]=[x-a*y for x,y in zip(A[i],A[j])]
        piv.append(k);j+=1
    assert len(piv)==d
    return all(not r[-1] for r in A[j:]) and all(A[i][-1].denominator==1 for i in range(j))


def lattice_tests():
    rng=Random(1205);checks=0
    for _ in range(160):
        d=rng.choice((2,3));base=tuple((0,*[int(i==j) for j in range(d)]) for i in range(d))
        c=[rng.randrange(-8,9) for _ in range(d)];b=rng.randrange(-12,13)
        q=intersect(base,c,b)
        if q is None:assert (gcd(*c)==0 and b!=0) or b%gcd(*c)!=0
        for z in product(range(-2,3),repeat=d):
            assert (q is not None and belongs(q,z))==(sum(x*y for x,y in zip(c,z))==b);checks+=1
        forms=(*base,*(tuple([rng.randrange(-2,3)]+[Q(rng.randrange(-5,6),rng.randrange(1,8)) for _ in range(d)]) for i in range(3)))
        q=integralize(forms)
        for z in product(range(-2,3),repeat=d):
            expected=all(Q(v).denominator==1 for v in evaluate(forms,z))
            assert belongs(q[:d],z)==expected;checks+=1
    S=[2,5,7];G={4:('*',2,2),12:('+',5,7),24:('*',12,2),6:('/',24,4)}
    L,C,info=maximal_affine(S,[6],G,[24,4]);assert len(C)==1
    assert len(C[0][0])==2 and not fixed(C[0][L.index(4)])
    for z in range(-5,6):
        vals=dict(zip(L,evaluate(C[0],(z,))))
        assert vals[24]==vals[4]*vals[6] and vals[6]==6
    S=[2,5,7];G={4:('*',2,2),12:('+',5,7),48:('*',4,12)}
    assert not maximal_affine(S,[48],G,[4,12])[1]
    return checks


def finite_tests():
    rng=Random(318);checked=states=crossings=0
    for _ in range(80):
        L=rng.randrange(5,11);S=[2,3];T=[rng.choice([v for v in range(1,L+1) if v not in S])]
        rest=[v for v in range(1,L+1) if v not in S+T];rng.shuffle(rest)
        a,b=rest[:2];rows=tuple((v,0,0) for v in S+T)+((a,1,0),(b,0,1))
        if len(rest)>2:rows+=((rest[2],rng.choice((-1,1)),rng.choice((-1,1))),)
        found=[]
        for r,g,s in point_iter(rows,S,T,L,state_cap=100000):
            if s is not None:assert s['complete'];states+=s['states'];continue
            V={v[0] for v in r if fixed(v)};live=set(S)
            for v,op in g.items():assert set(op[1:])<=live and value(*op,L)==v;live.add(v)
            assert set(T)<=live;found.append(V)
        eq,info=loss_equations(rows,S,T,L);assert info['complete']
        old=[r[0] for r in rows];old_live,allowed,blocked,_,_=deletion_masks(rows,S,T,L)
        helpers=[v for v in old if v not in set(S+T)]
        for z in product(range(1-a,L-a+1),range(1-b,L-b+1)):
            vals=evaluate(rows,z)
            if not all(1<=v<=L for v in vals):continue
            pool=concrete_recipes(vals,S,L);live,_=closure(S,pool,set(pool),{})
            if set(T)<=live:assert any(live<=V for V in found)
            checked+=1
            if len(set(vals))!=len(vals):continue
            for k,u in enumerate(helpers):
                if not blocked>>k&1:continue
                V=set(vals)-{vals[old.index(u)]};p=concrete_recipes(V,S,L);lv,_=closure(S,p,set(p),{})
                if not set(T)<=lv:continue
                # Some actual first crossing exists. Independently classify
                # all legal additions/products in the parameter dictionary.
                found_cross=False;linear=False
                for i,j,k2 in product(range(len(vals)),repeat=3):
                    mask=((old_live[i]&old_live[j]&~old_live[k2]&allowed[k2])|
                          (old_live[k2]&old_live[j]&~old_live[i]&allowed[i])|
                          (old_live[k2]&old_live[i]&~old_live[j]&allowed[j]))
                    if not mask>>k&1:continue
                    x,y,w=vals[i],vals[j],vals[k2]
                    if x+y==w:found_cross=True;linear=True
                    if x*y==w:
                        found_cross=True;linear|=fixed(rows[i]) or fixed(rows[j])
                assert found_cross;crossings+=1
                if linear:assert any(mask>>k&1 and sum(x*y for x,y in zip(c,z))==rhs for (c,rhs),mask in eq.items())
    return checked,states,crossings


def joint_fixture():
    S=[18,33,46,66];T=[100,191];L=500
    G={36:('+',18,18),64:('+',18,46),79:('+',33,46),112:('+',46,66),100:('+',36,64),191:('+',79,112)}
    D=set(S)|set(G);checks=0
    for a,b in ((36,64),(79,112)):
        for x in range(1,a+b):
            V=(D-{a,b})|{x,a+b-x};p=concrete_recipes(V,S,L)
            sp,*_=acquire(S,T,p)
            assert sp is None or len(sp)>=6;checks+=1
    p,stats=paired_entries(S,T,L,48,G)
    assert len(p)==5 and stats['complete'];replay(S,T,L,48,p)
    labels,charts,_=maximal_affine(S,T,G,[36,64,79,112]);assert len(charts)==1 and len(charts[0][0])==3
    return checks,p,stats


def retained_row():
    import json
    from pathlib import Path
    row=json.loads(Path(__file__).with_name('dictionary_width.json').read_text());D=row['dictionary_in_first_write_order'];S=D[:4];T=list(dict.fromkeys(row['missing_target_after_deleting_each_value']));L=row['value_limit'];G={};live=set(S)
    assert len(D)==243 and len(T)==30
    for v in D[4:]:
        M,_=ancestors(S,G);rr=[r for a in sorted(live) for b,r in partners(v,a,L) if b in live]
        G[v]=min(rr,key=lambda r:((M[r[1]]|M[r[2]]).bit_count(),r));live.add(v)
    G=prune(G,T)
    p,j=paired_entries(S,T,L,48,G);q,s=search(S,T,L,48,G,chart_cap=1,state_cap=100)
    print(json.dumps(dict(scope='retained reconstructed numerical dictionary, not organizer replay',paired=j,multiport=s,shorter=None if p is None and q is None else min(len(v) for v in (p,q) if v is not None)),sort_keys=True))


if __name__=='__main__':
    import sys
    print('integer lattice comparisons',lattice_tests())
    print('finite point/entry-state/deletion-crossing checks',finite_tests())
    print('independent line support exclusions and joint physical program',joint_fixture())
    if '--retained-row' in sys.argv:retained_row()
