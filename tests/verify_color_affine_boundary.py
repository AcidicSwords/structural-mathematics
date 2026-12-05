"""Independent actual-colouring tests; no oracle uses the guard recurrence."""
from itertools import product, combinations
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from color_affine_boundary import source, compile_region, lift_region, compile_graph, solve_graph, solve_affine_clauses, Form
import networkx as nx
rng=Random(373839)


def oracle(G,A,V,y):
    V=tuple(V);vals={e:f.eval(y) for e,f in A.items()}
    def rec(x,left):
        if not left:return x
        v=min(left,key=lambda v:sum(all(u not in x or c!=(x[u]+vals[u,v])%3 for u in G[v]) for c in range(3)))
        for c in range(3):
            if all(u not in x or c!=(x[u]+vals[u,v])%3 for u in G[v]):
                q=rec(x|{v:c},left-{v})
                if q is not None:return q
        return None
    return rec({u:y[u] for u in G if u not in V},set(V))


def check(G,A,H,g,values):
    want=oracle(G,A,H,values);bad=g.eval(values);assert bad==(want is None),(list(G.edges),H,values,g.tests,bad,want)
    got=lift_region(G,A,H,values);assert (got is None)==bad
    if got is not None:
        x=values|got;assert set(got)==set(H)
        assert all(x[v]!=(x[u]+A[u,v].eval(x))%3 for u,v in G.edges if u in H or v in H)
    clause=g.clause();assert (clause is None or any(f.eval(values)==0 for f in clause))==(not bad)
    return not bad

# Exhaust every connected graph on <=4 vertices, every gain assignment,
# and every connected induced low-degree region, all exterior colours.
checks=0;bad=0
for n in range(1,5):
    E=list(combinations(range(n),2))
    for mask in range(1<<len(E)):
        edges=[(*e,0) for j,e in enumerate(E) if mask>>j&1]
        G,A,_=source(n,edges,True)
        if not nx.is_connected(G):continue
        for sub in range(1,1<<n):
            H=tuple(v for v in G if sub>>v&1)
            if not nx.is_connected(G.subgraph(H)):continue
            guard=compile_region(G,A,H);O=tuple(v for v in G if v not in H)
            for gains in product(range(3),repeat=len(edges)):
                for c in product(range(3),repeat=len(O)):
                    y=dict(zip(range(n,n+len(edges)),gains))|dict(zip(O,c));good=check(G,A,H,guard,y);checks+=1;bad+=not good
print('exhaustive symbolic gain/colour fibers',checks,'nonextendable',bad,flush=True)

# Independent full graph solver, random and atlas. Gain labels can be nonzero.
checks=sat=0;maxnodes=0
for G0 in nx.graph_atlas_g():
    n=len(G0);E=[(u,v,0) for u,v in G0.edges];G,A,y=source(n,E)
    R=solve_graph(n,E);want=oracle(G,A,list(G),y)
    assert (R['status']=='SAT')==(want is not None)
    checks+=1;sat+=want is not None;maxnodes=max(maxnodes,R['nodes'])
for _ in range(320):
    n=rng.randrange(1,11);E=[(u,v,rng.randrange(3)) for u,v in combinations(range(n),2) if rng.randrange(4)==0];G,A,y=source(n,E)
    R=solve_graph(n,E);want=oracle(G,A,list(G),y)
    assert (R['status']=='SAT')==(want is not None);checks+=1;sat+=want is not None;maxnodes=max(maxnodes,R['nodes'])
print('whole graph decisions',checks,'SAT',sat,'max nodes',maxnodes,flush=True)

# Mixed tree/odd-cycle block interiors of arbitrary shape, each vertex
# exactly degree 3 after attaching external leaves. Sample all gain/exterior
# coordinates together from one symbolic compiler, independently check.
checks=bad=0
for _ in range(180):
    k=rng.randrange(1,6);H=nx.Graph();blocks=[]
    for i in range(k):
        m=rng.choice((1,1,3,5));B=tuple(range(len(H),len(H)+m));H.add_nodes_from(B);blocks.append(B)
        if m>1:H.add_edges_from(zip(B,B[1:]+B[:1]))
    for i in range(1,k):
        P=[v for B in blocks[:i] for v in B if H.degree(v)<3];Q=[v for v in blocks[i] if H.degree(v)<3]
        H.add_edge(rng.choice(P),rng.choice(Q))
    V=tuple(H);E=[(u,v,0) for u,v in H.edges];n=len(V)
    for v in V:
        for _ in range(3-H.degree(v)):E.append((v,n,0));n+=1
    G,A,_=source(n,E,True);guard=compile_region(G,A,V)
    for j in range(8):
        y={u:rng.randrange(3) for u in range(len(V),n)}|{n+i:(0 if j<4 else rng.randrange(3)) for i in range(len(E))}
        good=check(G,A,V,guard,y);checks+=1;bad+=not good
print('tree of cycles symbolic fibers',checks,'nonextendable',bad,flush=True)

# Large induced tree: all low vertices have total degree 3. A chosen
# proper edge-slot 3-colouring makes a verified obstruction; changing one
# external port yields a witness. No enumeration in the lift or compiler.
m=256;E=[(i,i+1,0) for i in range(m-1)];n=m;y={};tokens=[i%2 for i in range(m-1)]
for v in range(m):
    used={tokens[i] for i in (v-1,v) if 0<=i<m-1}
    for c in sorted(set(range(3))-used):E.append((v,n,0));y[n]=c;n+=1
G,A,_=source(n,E);H=tuple(range(m));guard=compile_region(G,A,H)
assert guard.eval(y) and lift_region(G,A,H,y) is None
v=m;y[v]=(y[v]+1)%3;assert not guard.eval(y) and lift_region(G,A,H,y) is not None
print('large tree',m,'boundary',n-m,'guard atoms',len(guard.tests),'affine clause atoms',len(guard.clause()),flush=True)
# Connected 64-vertex prism, no bridge or two-edge cut. Arbitrary gain
# assignments: all syndrome targets are realizable despite no pair reduction.
r=32;n=2*r;E=[(i,(i+1)%r,0) for i in range(r)]+[(r+i,r+(i+1)%r,0) for i in range(r)]+[(i,r+i,0) for i in range(r)]
G,A,_=source(n,E,True);assert nx.edge_connectivity(G)==3;guard=compile_region(G,A,tuple(G));assert not guard.possible
for j in range(24):
    y={n+i:rng.randrange(3) for i in range(len(E))};q=lift_region(G,A,tuple(G),y);assert q is not None
    assert all(q[v]!=(q[u]+A[u,v].eval(y))%3 for u,v in G.edges)
print('cubic prism all-target lift',n,'edges',len(E),'cycle rank',len(E)-n+1,'random targets',24,flush=True)
# 100 linked odd triangles, exact boundary guard and witness.
k=100;E=[];n=3*k
for i in range(k):E.extend(((3*i,3*i+1,0),(3*i+1,3*i+2,0),(3*i+2,3*i,0)))
for i in range(k-1):E.append((3*i+1,3*(i+1),0))
d=[0]*n
for u,v,_ in E:d[u]+=1;d[v]+=1
H=tuple(range(n));y={}
for u in H:
    if d[u]==2:E.append((u,n,0));y[n]=0;n+=1
G,A,_=source(n,E);g=compile_region(G,A,H);assert g.eval(y) and lift_region(G,A,H,y) is None
v=min(y);y[v]=1;assert not g.eval(y) and lift_region(G,A,H,y) is not None
print('large odd-cycle tree',len(H),'boundary',len(y),'guard atoms',len(g.tests),flush=True)
# A concrete conditional gain graph where every cycle gain is symbolic.
# K4 has a single missing gauge class, not merely a spectral condition.
G,A,_=source(4,[(*e,0) for e in combinations(range(4),2)],True);g=compile_region(G,A,tuple(G));assert len(g.tests)==3
assert sum(g.eval(dict(zip(range(4,10),t))) for t in product(range(3),repeat=6))==27
# Residual exact search can refuse, rather than certify a negative.
a,b=Form.var(0),Form.var(1)
assert solve_affine_clauses(((a,b),),[0,1],{},cap=0)['status']=='UNKNOWN'
print('all exact assertions passed',flush=True)

from color_affine_boundary import Guard, canonical_guard, at_most_two, project_guards, guarded_solve, solve_graph_projected
# Direct all-point check of the affine range criterion, including 3
# different forms which NEVER take three distinct values at one point.
a=Form.var(0);assert at_most_two((Form.const(0),a,Form.const(2)-a))
checks=0
for _ in range(400):
    n=rng.randrange(0,5);F=[Form(tuple((i,rng.randrange(3)) for i in range(-1,n))) for _ in range(rng.randrange(1,9))]
    assert at_most_two(F)==all(len({f.eval(dict(enumerate(y))) for f in F})<=2 for y in product(range(3),repeat=n));checks+=1
print('universal affine range tests',checks,flush=True)
# Projection of arbitrary mixtures of affine zero and nonzero guards,
# compare every remaining exterior fiber to all THREE original choices.
checks=solves=0;kinds={}
for _ in range(360):
    n=rng.randrange(1,6);G=[]
    for j in range(rng.randrange(0,7)):
        G.append(Guard((Form((i,rng.randrange(3)) for i in range(-1,n)),bool(rng.randrange(2))) for k in range(rng.randrange(1,4))))
    x=rng.randrange(n);O=[i for i in range(n) if i!=x];Q=project_guards(G,x,cap=1000);assert Q is not None
    P,H,kind=Q;kinds[kind]=kinds.get(kind,0)+1
    for b in product(range(3),repeat=len(O)):
        y=dict(zip(O,b));want=any(all(not g.eval(y|{x:a}) for g in G) for a in range(3))
        assert want==all(not g.eval(y) for g in P);checks+=1
    R=guarded_solve(G,list(range(n)),projection_cap=1000)
    want=any(all(not g.eval(dict(enumerate(y))) for g in G) for y in product(range(3),repeat=n))
    assert (R['status']=='SAT')==want;solves+=1
print('general guard projection fibers',checks,'whole systems',solves,'routes',kinds,flush=True)
# Connected original graph, min degree 3, linearly many high-degree core
# vertices. Odd-pentagon interiors induce degree-two effective restrictions.
k=48;N=k;E=[]
for i in range(k):
    B=list(range(N,N+5));N+=5
    E.extend((u,v,0) for u,v in zip(B,B[1:]+B[:1]))
    E.extend((v,i if j<3 else (i+1)%k,0) for j,v in enumerate(B))
R=solve_graph_projected(N,E);assert R['status']=='SAT' and R['core']==k and R['projected']==k and R['nodes']==1
print('connected high-degree projection',N,'edges',len(E),'core',R['core'],'projected',R['projected'],'residual',R['residual'],'branch nodes',R['nodes'],flush=True)
print('all extended assertions passed',flush=True)
checks=0
atlas=nx.graph_atlas_g()
for G0 in [g for g in atlas if len(g)<=5]+rng.sample([g for g in atlas if len(g)>5],60):
    n=len(G0);E=[(u,v,0) for u,v in G0.edges];G,A,y=source(n,E)
    R=solve_graph_projected(n,E,projection_cap=24);assert (R['status']=='SAT')==(oracle(G,A,list(G),y) is not None);checks+=1
print('integrated projected atlas decisions',checks,flush=True)
