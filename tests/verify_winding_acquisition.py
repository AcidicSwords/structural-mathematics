"""Independent cycle, sign, lattice and implication checks. No proof oracle
is allowed to stand in for original-source witness validation."""
from itertools import combinations,product
from random import Random
from pathlib import Path
from fractions import Fraction as Q
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import networkx as nx
from color_boundary import graph,valid
from color_winding import chart,offset
from winding_acquisition import (periods,crt_base,rounded_separator,verify_cycle_cut,
    complete_partial,star_complete,verify_star_cut,integer_chart,thin_periods,
    actual_cycles,projected_integer_rank,rebase_stars,solve_rank_zero_stars,
    harmonic_representatives,round_chart,dot,Implications)


def brute(B,fixed=None):
    fixed=fixed or {};return {periods(B,s) for s in product((-1,1),repeat=len(B['edges']))
        if tuple(x%3 for x in periods(B,s))==B['target'] and all(periods(B,s)[i]==v for i,v in fixed.items())}


def gain(n,E,rng):
    B=chart(graph(n,E));return chart(graph(n,E),tuple(rng.randrange(3) for _ in B['target']))

rng=Random(42);checks=cuts=0
for _ in range(500):
    n=rng.randrange(2,7);E=[e for e in combinations(range(n),2) if rng.randrange(2)];B=gain(n,E,rng);r=len(B['target']);t=tuple(Q(rng.randrange(-10,11),2) for _ in range(r));R=rounded_separator(B,t)
    G=nx.DiGraph();G.add_nodes_from(range(n));G.add_edges_from(B['edges']);G.add_edges_from((v,u) for u,v in B['edges']);A=offset(B,t);A0=offset(B,crt_base(B));pos={e:i for i,e in enumerate(B['edges'])};bad=False
    for C in nx.simple_cycles(G):
        W=[(pos[min(u,v),max(u,v)],1 if u<v else -1) for u,v in zip(C,C[1:]+C[:1])];x=sum(A[i]*k for i,k in W);b=(len(W)-sum(A0[i]*k for i,k in W))//2%3
        if x>len(W)-2*b:bad=True;break
    assert (R['status']=='CUT')==bad
    if bad:assert verify_cycle_cut(B,t,R);cuts+=1
    checks+=1
print('rounded-cycle separator',checks,'actual cuts',cuts,flush=True)
# Independent Boolean implication formula model oracle and all pinned pairs.
rng=Random(915);checks=0
for _ in range(240):
    n=rng.randrange(1,7);S=Implications(n);C=[tuple(rng.randrange(2*n) for _ in range(2)) for _ in range(rng.randrange(15))]
    for a,b in C:S.clause(a,b)
    def lit(x,j):return bool((x>>(j//2)&1)^(j%2))
    M=[x for x in range(1<<n) if all(lit(x,a) or lit(x,b) for a,b in C)];assert S.close()==bool(M)
    if M:
        for a,b in product(range(2*n),repeat=2):assert S.compatible((a,b))==any(lit(x,a) and lit(x,b) for x in M);checks+=1
print('pinned implication comparisons',checks,flush=True)

rng=Random(42);stats={};learned=0;wide=0
for n in range(1,6):
    E=list(combinations(range(n),2))
    for mask in range(1<<len(E)):
        B=chart(graph(n,[e for j,e in enumerate(E) if mask>>j&1]));r=len(B['target']);fixed={i:rng.choice(tuple(range(-B['length'][i],B['length'][i]+1,2))) for i in range(r) if rng.randrange(3)==0};fixed={i:v for i,v in fixed.items() if v%3==0}
        T=brute(B,fixed);R=complete_partial(B,fixed)
        if R['status']=='SAT':assert R['period'] in T and valid(graph(n,B['edges']),R['colors']);learned+=R['rounds']>0;wide+=R['rounds']>0 and R['max_residual_width']>1
        elif R['status']=='UNSAT':assert not T
        stats[R['status']]=stats.get(R['status'],0)+1
print('partial ordinary winding',stats,'learned SAT',learned,'wider than binary endpoint',wide,flush=True)
# Arbitrary target partial fibres and independent true witness validation.
rng=Random(44);stats={}
for _ in range(160):
    n=rng.randrange(2,7);E=[e for e in combinations(range(n),2) if rng.randrange(2)][:10];B=gain(n,E,rng);base=crt_base(B);fixed={i:b+6*rng.randrange(-1,2) for i,b in enumerate(base) if rng.randrange(3)==0};T=brute(B,fixed);R=complete_partial(B,fixed)
    if R['status']=='SAT':assert R['period'] in T and periods(B,R['signs'])==R['period']
    elif R['status']=='UNSAT':assert not T
    stats[R['status']]=stats.get(R['status'],0)+1
print('partial gain winding',stats,flush=True)

rng=Random(33);stats={};cuts=0
for _ in range(800):
    n=rng.randrange(1,7);E=[e for e in combinations(range(n),2) if rng.randrange(2)][:10];B=gain(n,E,rng);v=rng.randrange(n);base=crt_base(B)
    fixed={i:b+6*rng.randrange(-1,2) for i,b in enumerate(base) if v not in B['edges'][B['chords'][i]]};R=star_complete(B,fixed);T=brute(B,fixed)
    assert (R['status']=='SAT')==bool(T)
    if T:assert R['period'] in T and periods(B,R['signs'])==R['period']
    if R.get('reason')=='star lattice cut':assert verify_star_cut(B,fixed,R);cuts+=1
    stats[R['status']]=stats.get(R['status'],0)+1
print('exact star fibres',stats,'checked cancelling cycle cuts',cuts,flush=True)

rng=Random(33);stats={};rankchecks=thins=0
for _ in range(100):
    n=rng.randrange(2,6);E=[e for e in combinations(range(n),2) if rng.randrange(2)];B=gain(n,E,rng);G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(E);centres=[min(v for e in F for v in e) for F in nx.biconnected_component_edges(G)];H=rebase_stars(B,centres)
    T={s for s in product((-1,1),repeat=len(E)) if tuple(x%3 for x in periods(B,s))==B['target']};U={s for s in product((-1,1),repeat=len(E)) if tuple(x%3 for x in periods(H,s))==H['target']};assert T==U
    L=integer_chart(B);M=integer_chart(H);assert (L is None)==(M is None)
    if L:
        from sympy import Matrix
        rank,C=projected_integer_rank(B,L[1],centres);F=H['nonstar'];a=Matrix(len(F),len(M[1]),lambda i,j:M[1][j][F[i]]).rank();assert rank==a;rankchecks+=1
    R=solve_rank_zero_stars(B,centres)
    if R['status']=='SAT':assert T and R['signs'] in T
    elif R['status']=='UNSAT':assert not T
    stats[R['status']]=stats.get(R['status'],0)+1
    T1=thin_periods(B);assert T1['status']!='UNSAT' or not T
    if T1['status']=='CHART':
        thins+=len(T1['forced']);assert all(all(dot(w,periods(B,s))==b for w,b in T1['equations']) for s in T)
        for s in T:assert all(s[e]==k for e,k in T1['pins']) and all(s[e]==k*s[f] for e,f,k in T1['equalities'])
print('basis-independent projected rank',rankchecks,'rank-zero route',stats,'new singleton equations',thins,flush=True)
# Nonprimitive boundary period on the 10-vertex Möbius ladder: the square
# rank leaves one dimension; a real length-10 cycle has lattice step 12.
l=5;n=2*l;E=[(i,(i+1)%n) for i in range(n)]+[(i,i+l) for i in range(l)];B=chart(graph(n,E));pos={e:i for i,e in enumerate(B['edges'])};W=tuple(sorted((pos[min(i,(i+1)%n),max(i,(i+1)%n)],1 if i<(i+1)%n else -1) for i in range(n)));w=tuple(dict(W).get(e,0) for e in B['chords']);L=thin_periods(B,actual_cycles(B)+((w,W,n),));assert B['homology']==1 and L['rank']==0 and L['forced'][0][-2:]==(12,0)
print('nonprimitive cycle',L['history'],'step',12,'length',10,flush=True)
# Global colour reversal can select an odd period without splitting a branch.
B=chart(graph(5,[(i,(i+1)%5) for i in range(5)]));L=thin_periods(B,orient_one=True);assert L['rank']==0 and L['symmetry'] is not None and L['base'] in brute(B)
# Actual shortest-cycle directions in arbitrary quotient vs independent all
# simple cycles. Zero directions are never mistaken for thin directions.
rng=Random(997);tests=0
for _ in range(80):
    n=rng.randrange(2,7);E=[e for e in combinations(range(n),2) if rng.randrange(2)];B=chart(graph(n,E));r=len(B['target']);K=tuple(rng.randrange(-2,3) for _ in range(r));A=[L for w,W,L in actual_cycles(B) if dot(w,K)]
    G=nx.DiGraph();G.add_edges_from(B['edges']);G.add_edges_from((v,u) for u,v in B['edges']);pos={B['edges'][e]:i for i,e in enumerate(B['chords'])};D=[]
    for C in nx.simple_cycles(G):
        w=[0]*r
        for u,v in zip(C,C[1:]+C[:1]):
            i=pos.get((min(u,v),max(u,v)))
            if i is not None:w[i]+=1 if u<v else -1
        if dot(w,K):D.append(len(C))
    assert min(A,default=0)==min(D,default=0);tests+=1
print('shortest actual receiver cycles',tests,flush=True)
# Simultaneous exact lattice rounding on odd tori, including a badly
# sheared basis recovered by a verified unimodular LLL transform.
for l in (5,7):
    G=nx.convert_node_labels_to_integers(nx.grid_2d_graph(l,l,periodic=True));B=chart(graph(len(G),G.edges));base,K=integer_chart(B);assert len(K)==2
    K=(K[0],tuple(b+20*a for a,b in zip(*K)));K,U=harmonic_representatives(B,K);R=round_chart(B,base,K,U);assert R['status']=='SAT' and valid(graph(len(G),G.edges),R['colors']);print('harmonic rounding',l,'integer coordinates',R['rounded'],'maximum edge load',R['maximum'],flush=True)
# Apex attached to separated vertices of a square grid; square homology
# leaves eight periods, but none remains integral after the star reduction.
G=nx.grid_2d_graph(7,7);G=nx.convert_node_labels_to_integers(G,label_attribute='coord');v=len(G);G.add_node(v);neighbors=[i for i,d in G.nodes(data=True) if i!=v and d['coord'][0]%3==0 and d['coord'][1]%3==0];G.add_edges_from((v,i) for i in neighbors);a=graph(len(G),G.edges);B=chart(a);centres=[v if any(v in e for e in F) else min(x for e in F for x in e) for F in nx.biconnected_component_edges(G)];R=solve_rank_zero_stars(B,centres);assert R['status']=='SAT' and valid(a,R['colors']) and R['square_rank']==8 and R['eliminated']==8
print('apex square grid',len(G),len(G.edges),'square rank',R['square_rank'],'integer rank',R['remaining_integer_rank'],'eliminated',R['eliminated'],'difference constraints',R['constraints'],flush=True)
print('all exact winding acquisition assertions passed',flush=True)
