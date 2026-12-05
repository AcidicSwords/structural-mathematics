"""Finite independent oracle checks for CR.07–09; no timing claims."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from itertools import product, combinations_with_replacement
from math import factorial, lcm
from random import Random
from sympy import Matrix, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form
from residual_frontier import close, frontier, verify, basis, mv

rng=Random(27071)
def add(x,y,m): return tuple((a+b)%m for a,b in zip(x,y))
def scale(a,x,m): return tuple(a*b%m for b in x)
def span(vs,d,m):
    S={(0,)*d}
    for v in vs:
        if v not in S:
            S={add(x,scale(a,v,m),m) for x in S for a in range(m)}
    return S
def mm(B,C,p):
    return tuple(tuple(sum(a*b for a,b in zip(row,col))%p for col in zip(*C)) for row in B)
def random_matrix(n,k,p):
    return tuple(tuple(rng.randrange(p) for _ in range(k)) for _ in range(n))
def oracle(seeds,actions,allowed,p,d):
    S=span(seeds,d,p)
    while True:
        N=span(list(S)+[mv(actions[a],v,p) for a in allowed for v in S],d,p)
        if N==S: return S
        S=N

sums={'systems':0,'independent_subsets':0,'frontier_queries':0,'ordinary_queries':0,'factor_C_queries':0,'factor_B_queries':0,'rank_one_ambiguity_checks':0}
for trial in range(120):
    p,d=rng.choice([(2,4),(3,3),(2,5)])
    seeds=[tuple(rng.randrange(p) for _ in range(d)) for j in range(1+trial%2)]
    baseline=(0,) if trial%3 else ()
    colours=((1,),(2,3),(4,)) if trial%2 else ((1,),(2,),(3,))
    ids=baseline+tuple(a for group in colours for a in group)
    factors={a:(random_matrix(d,1+(a%2),p),random_matrix(1+(a%2),d,p)) for group in colours for a in group}
    A={a:mm(*factors[a],p) if a in factors else random_matrix(d,d,p) for a in ids}
    prior=[]
    for i,group in enumerate(colours):
        allowed=tuple(a for a in ids if a not in group)
        T=close(seeds,A,allowed,p,d)
        assert verify(seeds,A,allowed,T,p,d)
        assert span([t.vector for t in T],d,p)==oracle(seeds,A,allowed,p,d)
        prior.append(T); sums['independent_subsets']+=1
    exact=oracle(seeds,A,ids,p,d)
    plain,meta=frontier(A,baseline,colours,prior,p,d)
    factored,meta2=frontier(A,baseline,colours,prior,p,d,factors)
    for tags in (plain,factored):
        assert verify(seeds,A,ids,tags,p,d)
        assert span([t.vector for t in tags],d,p)==exact
    delta=meta['delta']; widths=meta['widths']; counts=meta['counts']; counts2=meta2['counts']
    assert meta2['delta']==delta and meta2['widths']==widths
    expected=len(baseline)*delta+sum(len(group)*(g+delta) for group,g in zip(colours,widths))
    assert sum(c['ambient'] for c in counts.values())==expected
    for a in factors:
        assert counts2[a]['B']<=len(factors[a][1])
        assert counts2[a]['C']==counts[a]['ambient']
    sums['systems']+=1; sums['frontier_queries']+=expected
    sums['ordinary_queries']+=len(ids)*len(plain)
    sums['factor_C_queries']+=sum(c['C'] for c in counts2.values())
    sums['factor_B_queries']+=sum(c['B'] for c in counts2.values())
print('frontier',sums)
# Dense chain fixture with many already acquired directions. All prior modules
# are actual source word bases, and the new interaction is one dimension.
p=2; d=128
seeds=[(1,)+(0,)*(d-1)]
A={0:tuple(tuple(int(i==j+1 and i<d-1) for j in range(d)) for i in range(d)),
   1:tuple(tuple(int(i==d-1 and j==d-2) for j in range(d)) for i in range(d))}
prior=[close(seeds,A,[1],p,d),close(seeds,A,[0],p,d)]
T,meta=frontier(A,(),((0,),(1,)),prior,p,d)
assert verify(seeds,A,(0,1),T,p,d) and len(T)==d and meta['delta']==1
print('chain',{'dimension':d,'widths':meta['widths'],'delta':meta['delta'],'frontier_queries':sum(c['ambient'] for c in meta['counts'].values()),'fresh_queries':2*d})
# Rank-one oracle ambiguity: one unqueried component changes closure while
# all queries and every prior proper-subset module agree (k=1).
for d in range(2,10):
    for l in range(1,d):
        unit=lambda i: tuple(int(j==i) for j in range(d))
        seeds=[unit(i) for i in range(l)]
        Z=tuple((0,)*d for _ in range(d))
        for j in range(l):
            E=tuple(tuple(int(r==l and c==j) for c in range(d)) for r in range(d))
            assert all(mv(E,x,2)==mv(Z,x,2) for i,x in enumerate(seeds) if i!=j)
            assert len(close(seeds,{0:E},(0,),2,d))==l+1
            assert len(close(seeds,{0:Z},(0,),2,d))==l
            sums['rank_one_ambiguity_checks']+=1
print('rank_one_ambiguity_checks',sums['rank_one_ambiguity_checks'])

# CR.08: exhaustive module pairs and ALL endomorphisms of (Z/4)^2.
p,e,d=2,2,2;m=p**e
V=list(product(range(m),repeat=d)); zero=(0,0)
mods=sorted({frozenset(span((u,v),d,m)) for u,v in combinations_with_replacement(V,2)},key=lambda S:(len(S),sorted(S)))
As=[(a[:2],a[2:]) for a in product(range(m),repeat=4)]
imgs=[{v:mv(A,v,m) for v in V} for A in As]
robust=0; scaled_checks=0; query_min=0
for M in mods:
    b=next(t for t in range(e+1) if all(scale(p**t,v,m) in M for v in V))
    S=frozenset(scale(p**(e-b),v,m) for v in M)
    preserved=[all(f[x] in M for x in M) for f in imgs]
    for f,ok in zip(imgs,preserved):
        assert ok==all(f[x] in S for x in S);scaled_checks+=1
    for H in mods:
        compatible=[i for i,f in enumerate(imgs) if all(f[x]==zero for x in H)]
        assert all(preserved[i] for i in compatible)==(S<=H);robust+=1
        J=span(list(H)+list(S),d,m)
        pJ=span(list(H)+[scale(p,x,m) for x in J],d,m)
        mu=(len(J)//len(pJ)).bit_length()-1
        assert 2**mu==len(J)//len(pJ)
        q=0 if S<=H else 1 if any(S<=span(list(H)+[v],d,m) for v in V) else 2
        assert mu==q;query_min+=1
print('arithmetic',{'submodules':len(mods),'all_endomorphisms':len(As),'scaled_checks':scaled_checks,'ambiguity_pairs':robust,'minimum_query_checks':query_min})

# CR.09: single composite modulus exact membership (integer HNF oracle).
def integer_span(A): return hermite_normal_form(A)
def inside(H,v):
    if H.cols==0: return all(a==0 for a in v)
    try: x,params=H.gauss_jordan_solve(v)
    except ValueError: return False
    return not params.rows and all(z.q==1 for z in x)
cutoffs=0; positives=0; negatives=0; bits=0
for trial in range(80):
    d=rng.randrange(1,5); k=rng.randrange(0,d+2)
    A=Matrix(d,k,lambda i,j:rng.randrange(-5,6))
    if trial%3==0 and d>1: A[d-1,:]=zeros(1,k)
    H=integer_span(A);t=H.cols
    if t:
        rows=list(H.T.rref()[1]); det=abs(int(H[rows,:].det()))
    else: det=1
    for rep in range(5):
        v=A*Matrix(k,1,lambda i,j:rng.randrange(-3,4)) if rep%2==0 else Matrix(d,1,lambda i,j:rng.randrange(-10,11))
        B=max([1]+[abs(int(z)) for z in H]+[abs(int(z)) for z in v])
        m=det*(factorial(t+1)*B**(t+1)+1) if t<d else max(2,2*det)
        direct=inside(H,v)
        reduced=inside(integer_span(H.row_join(m*eye(d))),v)
        assert direct==reduced
        cutoffs+=1; positives+=int(direct); negatives+=int(not direct); bits=max(bits,m.bit_length())
print('integer_cutoff',{'comparisons':cutoffs,'members':positives,'nonmembers':negatives,'largest_modulus_bits':bits})

# Sharp proper-closure fixture: old subspace large, both entry widths 1.
d=100; l=96; p=2
unit=lambda i: tuple(int(j==i) for j in range(d))
seeds=[unit(i) for i in range(l)]
A={0:tuple(tuple(int((i,j)==(l,0)) for j in range(d)) for i in range(d)),
   1:tuple(tuple(int((i,j) in ((l+1,0),(l+2,l))) for j in range(d)) for i in range(d))}
prior=[close(seeds,A,[1],p,d),close(seeds,A,[0],p,d)]
T,meta=frontier(A,(),((0,),(1,)),prior,p,d)
assert verify(seeds,A,(0,1),T,p,d) and len(T)==l+3<d
assert meta['widths']==[1,1] and meta['delta']==1
assert sum(c['ambient'] for c in meta['counts'].values())==4
print('proper_frontier',{'dimension':d,'old_dimension':l+2,'result_dimension':len(T),'widths':meta['widths'],'delta':meta['delta'],'frontier_queries':4,'fresh_queries':2*len(T)})


# All-order compiler: independent actual closure for every subset.
from residual_frontier import acquire_interactions, reconstruct
count=0; checks=0; qsum=0; bound_sum=0; candidate_sum=0
for rep in range(64):
    p,d=2,4; k=4
    seeds=[tuple(rng.randrange(p) for _ in range(d))]
    baseline=(0,) if rep%2 else ()
    colours=tuple((i+1,) for i in range(k))
    ids=baseline+tuple(i+1 for i in range(k))
    A={a:random_matrix(d,d,p) for a in ids}
    if rep%3:
        A.update({a:tuple(tuple(rng.randrange(p) if i==j+1 else 0 for j in range(d)) for i in range(d)) for a in ids})
    D=close(seeds,A,baseline,p,d)
    active,reports=acquire_interactions(A,baseline,colours,D,p,d)
    for I in range(1<<k):
        allowed=baseline+tuple(i+1 for i in range(k) if I>>i&1)
        result=reconstruct(active,I,p,d)
        assert verify(seeds,A,allowed,result,p,d)
        actual=oracle(seeds,A,allowed,p,d)
        assert span([t.vector for t in result],d,p)==actual
        if I:
            lower=span([t.vector for i in range(k) if I>>i&1 for t in reconstruct(active,I^(1<<i),p,d)],d,p)
            assert len(actual)==len(lower)*2**len(active.get(I,()))
        checks+=1
    for I,meta in reports.items():
        assert all(g<=len(active.get(I^(1<<i),())) for g,i in zip(meta['widths'],[i for i in range(k) if I>>i&1]))
    q=sum(c['ambient'] for m in reports.values() for c in m['counts'].values())
    bound=k*len(D)+(len(baseline)+k)*sum(len(part) for I,part in active.items() if I)
    assert q<=bound
    assert len(reports)<=sum(k-I.bit_count() for I,part in active.items() if part)
    qsum+=q;bound_sum+=bound;candidate_sum+=len(reports);count+=1
print('all_order',{'systems':count,'subset_checks':checks,'actual_queries':qsum,'sum_bound':bound_sum,'candidates':candidate_sum})
# Million potential subsets, two nonempty active birth modules.
k=20;d=4;p=2;seeds=[(1,0,0,0)]
A={a:tuple(tuple(int((a,i,j) in ((1,1,0),(2,2,1))) for j in range(d)) for i in range(d)) for a in range(1,k+1)}
D=close(seeds,A,(),p,d)
active,reports=acquire_interactions(A,(),tuple((i+1,) for i in range(k)),D,p,d)
assert set(active)=={0,1,3}
assert verify(seeds,A,tuple(A),reconstruct(active,(1<<k)-1,p,d),p,d)
q=sum(c['ambient'] for m in reports.values() for c in m['counts'].values())
assert q<=k*3
print('sparse_support',{'colours':k,'potential_subsets':1<<k,'candidates':len(reports),'active_nonempty':len(active)-1,'source_queries':q})

# Source tag and malformed input rejection.
from residual_frontier import Tag
assert not verify(seeds,A,tuple(A),[Tag((0,1,0,0),0,())],p,d)
try:
    mv(((1,0),),(1,),2)
    raise AssertionError('malformed dimension accepted')
except ValueError:
    pass
try:
    basis([Tag((1.5,0),0)],2,2)
    raise AssertionError('noninteger residue accepted')
except TypeError:
    pass
print('negative_source_checks',3)
