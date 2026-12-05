"""Independent signed period and graph oracles; actual negative-cycle replay."""
from itertools import product,combinations
from collections import defaultdict
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from color_winding import chart,solve,difference_lift,period_options,fibre_moves
from color_boundary import graph,from_mask,valid
from color_syndrome import cycle_columns

rng=Random(70326);checks=fc=cuts=moves=0
for n in range(6):
    for m in range(1<<(n*(n-1)//2)):
        a=from_mask(n,m);B=chart(a);C=B['columns'];r=len(B['target']);E=B['edges'];D=defaultdict(list)
        # Direct sign enumeration on original edges; no projected search.
        for x in product((-1,1),repeat=len(E)):
            t=tuple(sum(s*c[i] for s,c in zip(x,C)) for i in range(r))
            if all(v%3==0 for v in t):D[t].append(x)
        R=solve(a);assert (R['status']=='SAT')==bool(D)
        if D:assert valid(a,R['colors']) and R['signs'] in D[R['period']]
        # Every actual period survives the square chart. Every admitted
        # candidate is decided by independent enumeration of the full fibre.
        Q=set(period_options(B));assert set(D)<=Q
        for t in Q:
            L=difference_lift(B,t);assert (L['status']=='SAT')==(t in D)
            if L['status']=='CUT':assert sum(e[2] for e in L['cycle'])<0;cuts+=1
            if t in D:
                for s in D[t][:2]:
                    # Recover integer rooted height by direct tree integration.
                    tree=[[] for _ in a]
                    for j in B['tree']:
                        u,v=E[j];tree[u].append((v,s[j]));tree[v].append((u,-s[j]))
                    p=[None]*n
                    for i in range(n):
                        if p[i] is not None:continue
                        p[i]=0;W=[i]
                        for u in W:
                            for v,d in tree[u]:
                                if p[v] is None:p[v]=p[u]+d;W.append(v)
                    q=tuple((v-b)//2 for v,b in zip(p,B['rho']));M=fibre_moves(B,t,L['potential'],q);moves+=len(M)
            fc+=1
        checks+=1
print('whole graph comparisons',checks,'period fibres',fc,'negative cuts',cuts,'monotone cut shifts',moves,flush=True)
# Arbitrary gain/target, compare signed solutions at every residue on random
# graphs. Balanced-square filtering is essential.
checks=0
for _ in range(120):
    n=rng.randrange(1,7);E=rng.sample(list(combinations(range(n),2)),rng.randrange(min(10,n*(n-1)//2)+1));a=graph(n,E);B=chart(a);C=B['columns'];r=len(B['target']);t=tuple(rng.randrange(3) for _ in range(r))
    D={tuple(sum(s*c[i] for s,c in zip(x,C)) for i in range(r)) for x in product((-1,1),repeat=len(E))};D={w for w in D if tuple(x%3 for x in w)==t}
    R=solve(a,t);assert (R['status']=='SAT')==bool(D)
    if D:assert R['period'] in D
    checks+=1
print('arbitrary gain targets',checks,flush=True)
# Source-specific homology can vanish on a large nonbipartite graph: the
# Mycielskian of an odd cycle, all independent square windings vanish.
import networkx as nx
for n in (5,7,11,31):
    G=nx.mycielskian(nx.cycle_graph(n));a=graph(len(G),G.edges);R=solve(a);assert R['status']=='UNSAT' and R['homology']==0 and R['tested']==0
    print('odd Mycielskian',n,len(G),len(G.edges),R,flush=True)
# High cycle rank yet few period coordinates: a square-grid torus. The two
# noncontractible period variables remain, independent of the grid size.
for side in (5,7,12):
    G=nx.grid_2d_graph(side,side,periodic=True);G=nx.convert_node_labels_to_integers(G);a=graph(len(G),G.edges);R=solve(a,cap=10000)
    assert R['homology']==2 and R['status']=='SAT' and valid(a,R['colors'])
    print('toroidal grid',side,'vertices',len(G),'cycle rank',R['cycle_rank'],'free periods',R['homology'],'tested',R['tested'],flush=True)
print('all assertions passed',flush=True)

# Check all bounded integer periods (including inconsistent combined values)
# without filtering by mod3 or square equations. Test actual negative cycles.
from color_winding import optimal_fibre
checks=cuts=optimizations=0
for trial in range(200):
    n=rng.randrange(2,7);allE=list(combinations(range(n),2));E=rng.sample(allE,rng.randrange(min(10,len(allE))+1));a=graph(n,E);B=chart(a);C=B['columns'];r=len(B['target']);D=defaultdict(list)
    for x in product((-1,1),repeat=len(E)):
        t=tuple(sum(s*c[i] for s,c in zip(x,C)) for i in range(r));D[t].append(x)
    # Random arbitrary integral periods; include larger-than-range values
    # and jointly conflicting but individually bounded periods.
    for j in range(20):
        t=tuple(rng.randrange(-k-2,k+3,2) for k in B['length']);R=difference_lift(B,t)
        assert (R['status']=='SAT')==(t in D)
        if R['status']=='CUT':assert sum(e[2] for e in R['cycle'])<0;cuts+=1
        checks+=1
    t=rng.choice(list(D));vc=[tuple(rng.randrange(-3,5) for _ in range(2*n+1)) for _ in range(n)];ec=[(rng.randrange(-4,5),rng.randrange(-4,5)) for _ in E]
    def cost(s):
        adj=[[] for _ in a]
        for j in B['tree']:
            u,v=B['edges'][j];adj[u].append((v,s[j]));adj[v].append((u,-s[j]))
        p=[None]*n
        for i in range(n):
            if p[i] is not None:continue
            p[i]=0;Q=[i]
            for u in Q:
                for v,b in adj[u]:
                    if p[v] is None:p[v]=p[u]+b;Q.append(v)
        q=[(x-y)//2 for x,y in zip(p,B['rho'])]
        return sum(vc[v][q[v]+n] for v in range(n))+sum(ec[j][int(x==1)] for j,x in enumerate(s))
    R=optimal_fibre(B,t,vc,ec);assert R['cost']==min(map(cost,D[t])) and R['signs'] in D[t];optimizations+=1
print('arbitrary period fibres',checks,'negative cycle witnesses',cuts,'exact optimal fibre comparisons',optimizations,flush=True)

# #BIS embedding: two adjacent anchors, each opposite side attaches to its
# anchor. All fundamental cycles are squares; count by original colours.
from color_cycle_receiver import solve_graph
checks=0
for l,r in [(1,1),(2,2),(2,3),(3,3)]:
    X=list(range(2,2+l));Y=list(range(2+l,2+l+r));pairs=list(product(X,Y));n=2+l+r
    for _ in range(30):
        H=[e for e in pairs if rng.randrange(2)];E=[(0,1)]+[(1,v) for v in X]+[(0,v) for v in Y]+H;a=graph(n,E)
        want=sum(all(not((s>>(u-2)&1) and (s>>(v-2)&1)) for u,v in H) for s in range(1<<(l+r)))
        B=chart(a);assert B['homology']==0
        R=solve_graph(a);assert R['count']==2*want
        checks+=1
print('square-homology-zero modular-count embeddings',checks,flush=True)
print('all extended winding assertions passed',flush=True)

from color_winding import winding_lattice
from sympy import Matrix
checks=0;empty=0
for _ in range(100):
    n=rng.randrange(2,7);E=rng.sample(list(combinations(range(n),2)),rng.randrange(min(11,n*(n-1)//2)+1));a=graph(n,E);B=chart(a);t=tuple(rng.randrange(3) for _ in B['target']);B=chart(a,t);Q=list(period_options(B));R=winding_lattice(B)
    if R is None:assert not Q;empty+=1
    else:
        base,K=R
        for p in Q:
            if K:
                sol,_=Matrix(K).T.gauss_jordan_solve(Matrix([x-y for x,y in zip(p,base)]));assert all(a.q==1 for a in sol)
            else:assert p==base
    checks+=1
print('Smith period lattice comparisons',checks,'empty lattices',empty,flush=True)
print('all Smith assertions passed',flush=True)

G=nx.mycielskian(nx.cycle_graph(5));assert winding_lattice(chart(graph(len(G),G.edges))) is None
print('explicit empty period lattice passed',flush=True)
