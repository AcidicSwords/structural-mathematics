"""Independent brute-force oracle for sign-incidence boundary and frames."""
from itertools import product,combinations
from random import Random
from pathlib import Path
import sys
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from color_affine_boundary import Form,Guard,scale,coeff
from color_sign_boundary import (compile_boundary,lift_boundary,solve_framed,project_frame,Frame)
rng=Random(90807)

def rows_from_edges(n,E,signs):
    R=[[] for _ in range(n)]
    for i,((u,v),(a,b)) in enumerate(zip(E,signs)):
        R[u].append((i,a));R[v].append((i,b))
    return R

def all_sums(R):
    I=sorted({i for row in R for i,a in row})
    for x in product((1,2),repeat=len(I)):
        z=dict(zip(I,x));yield tuple(sum(a*z[i] for i,a in row)%3 for row in R)

def valid(R,T,x,z):
    return all(sum(a*z[i] for i,a in row)%3!=t.eval(x) for row,t in zip(R,T))

systems=fibers=lifts=0
# Every simple labelled graph through four vertices, with every relative
# sign pattern (the first endpoint can be normalized by a sign change).
for n in range(1,5):
    E0=list(combinations(range(n),2));T=[Form.var(i) for i in range(n)]
    for st in product((0,1,2),repeat=len(E0)):
        E=[e for e,v in zip(E0,st) if v];R=rows_from_edges(n,E,[(1,v) for v in st if v]);G=compile_boundary(R,T)
        sums=list(all_sums(R))
        for y in product(range(3),repeat=n):
            x=dict(enumerate(y));want=any(all(a!=b for a,b in zip(s,y)) for s in sums)
            assert want==all(not g.eval(x) for g in G),(R,y,G)
            if n<=3 or rng.randrange(15)==0:
                z=lift_boundary(R,T,x);assert (z is not None)==want
                if z is not None:assert valid(R,T,x,z);lifts+=1
            fibers+=1
        systems+=1
print('all relative-sign simple graphs',dict(systems=systems,exterior_fibers=fibers,actual_lifts=lifts),flush=True)
# Arbitrary parallel and half-edge incidence. Arbitrary signs at both ends.
checks=0
for _ in range(180):
    n=rng.randrange(1,6);R=[[] for _ in range(n)]
    for j in range(rng.randrange(0,8)):
        for v in rng.sample(range(n),rng.randrange(1,min(n,2)+1)):R[v].append((j,rng.choice((1,2))))
    T=[Form.var(i) for i in range(n)];G=compile_boundary(R,T);sums=list(all_sums(R))
    for _ in range(10):
        y=tuple(rng.randrange(3) for _ in range(n));x=dict(enumerate(y));want=any(all(a!=b for a,b in zip(s,y)) for s in sums)
        z=lift_boundary(R,T,x);assert want==all(not g.eval(x) for g in G)==(z is not None)
        if want:assert valid(R,T,x,z)
        checks+=1
print('parallel and single-occurrence fibers',checks,flush=True)
# Larger genuine noncycle blocks. Both spanning cycles plus chords and
# nonspanning cycles with ears are exercised by randomized graph topology.
checks=0
for _ in range(120):
    n=rng.randrange(5,18);E={tuple(sorted((i,(i+1)%n))) for i in range(n)}
    E.update(tuple(sorted(rng.sample(range(n),2))) for j in range(rng.randrange(1,n+1)))
    if len(E)==n:continue
    R=rows_from_edges(n,sorted(E),[(rng.choice((1,2)),rng.choice((1,2))) for _ in E])
    T=[Form.var(i) for i in range(n)];assert compile_boundary(R,T)==()
    for _ in range(4):
        x={i:rng.randrange(3) for i in range(n)};z=lift_boundary(R,T,x);assert z is not None and valid(R,T,x,z);checks+=1
print('noncycle universal witnesses',checks,flush=True)
# A long tree: its exact failure is one guard, on independent target values.
n=256;R=rows_from_edges(n,[(i,i+1) for i in range(n-1)],[(1,1)]*(n-1));T=[Form.var(i) for i in range(n)];G=compile_boundary(R,T)
assert len(G)==1 and len(G[0].tests)<=n
for _ in range(40):
    x={i:rng.randrange(3) for i in range(n)};z=lift_boundary(R,T,x);assert (z is None)==G[0].eval(x)
# Deliberately create a failed exterior: forced signs alternate? Choose
# all c_i equal to the contributions of a prescribed all-one assignment at
# root, and force all edges to one from right to left.
x={0:1,n-1:2,**{i:0 for i in range(1,n-1)}}
assert G[0].eval(x) and lift_boundary(R,T,x) is None
x[0]=0;assert not G[0].eval(x) and lift_boundary(R,T,x) is not None
print('large path',dict(rows=n,signs=n-1,guard_atoms=len(G[0].tests)),flush=True)
# Frame change, complex guards, nonzero signs, fixed exterior and full
# original witnesses. No basis or independence promise is supplied.
checks=0
for _ in range(260):
    n=rng.randrange(1,6);m=rng.randrange(0,10)
    def randf():return Form([(i,rng.randrange(3)) for i in range(n+1)]+[(-1,rng.randrange(3))])
    G=[Guard(((randf(),False),)) for j in range(m)]+[Guard(tuple((randf(),rng.choice((False,True))) for i in range(2))) for j in range(rng.randrange(3))]
    y={n:rng.randrange(3)}
    want=any(all(not g.eval(dict(enumerate(x))|y) for g in G) for x in product(range(3),repeat=n))
    z=solve_framed(G,range(n),y,projection_cap=32)
    assert (z['status']=='SAT')==want
    if want:assert all(not g.eval(y|z['witness']) for g in G)
    checks+=1
print('mixed guarded frame decisions',checks,flush=True)
# Test exact symbolic projection before solving the retained coordinates.
checks=0
for _ in range(70):
    n=4;G=[Guard(((Form([(i,rng.randrange(3)) for i in range(n+2)]+[(-1,rng.randrange(3))]),False),)) for j in range(7)]
    F,I,rows,T,H=project_frame(G,range(n));J=[i for i in F.ids if i not in I]
    for y in product(range(3),repeat=2):
        v=dict(zip((n,n+1),y))
        for w in product(range(3),repeat=len(J)):
            z=v|dict(zip(J,w))
            want=any(all(not g.eval(v|F.lift(z|dict(zip(I,s)))) for g in G) for s in product((1,2),repeat=len(I)))
            assert want==all(not g.eval(z) for g in H)
            checks+=1
print('symbolic frame exterior fibers',checks,flush=True)
# Dense affine frame; all original coordinates mix, but the true sign
# incidence is a two-connected degree-four graph. No search is needed.
K=nx.grid_2d_graph(8,8,periodic=True);K=nx.convert_node_labels_to_integers(K);E=list(K.edges);m=len(E)
basis=[Form(tuple((j,1) for j in range(i+1))) for i in range(m)]
G=[Guard(((f,False),)) for f in basis];R=rows_from_edges(len(K),E,[(1,rng.choice((1,2))) for _ in E])
for row in R:
    f=Form.const(rng.randrange(3))
    for j,a in row:f=f+scale(basis[j],a)
    G.append(Guard(((f,False),)))
Z=solve_framed(G,range(m),search_cap=1);assert Z['status']=='SAT' and Z['sign_eliminated']==m and Z['frame_residual']==0
print('dense affine frame',dict(original_variables=m,source_guards=len(G),**{k:v for k,v in Z.items() if k!='witness'}),flush=True)
print('all sign-boundary assertions passed',flush=True)
from color_sign_boundary import solve_graph_framed
checks=0
for G in nx.graph_atlas_g():
    if not 1<=len(G)<=5:continue
    E=[(u,v,rng.randrange(3)) for u,v in G.edges]
    want=any(all((x[v]-x[u])%3!=g for u,v,g in E) for x in product(range(3),repeat=len(G)))
    R=solve_graph_framed(len(G),E,projection_cap=24);assert (R['status']=='SAT')==want
    if want:assert all((R['witness'][v]-R['witness'][u])%3!=g for u,v,g in E)
    checks+=1
print('full gain-graph frame decisions',checks,flush=True)
