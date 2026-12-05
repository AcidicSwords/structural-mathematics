"""Independent enumeration of simple directed cycles and finite-group joins."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
from pathlib import Path
from heapq import heappop,heappush
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import networkx as nx
from color_boundary import graph
from color_winding import chart
from winding_acquisition import crt_base,integer_chart,rounded_separator
from winding_divisor import source_arcs,divisor_separator,verify_divisor_cut


def oracle(B,b,K,z,d):
    A=source_arcs(B,b,K);h=len(K);D=nx.DiGraph();D.add_nodes_from(range(B['n']));D.add_edges_from((u,v) for u,v,*_ in A);pos={(u,v):i for i,(u,v,*_) in enumerate(A)};local={}
    for C in nx.simple_cycles(D):
        ids=[pos[u,v] for u,v in zip(C,C[1:]+C[:1])];c=sum(A[i][2] for i in ids);L=tuple(sum(A[i][3][j] for i in ids) for j in range(h));w=c+sum(x*y for x,y in zip(L,z));g=tuple(x%d for x in (*L,c))
        if w<0:return True
        local[g]=min(w,local.get(g,w))
    # Every balanced arc multiset decomposes into simple directed cycles.
    # This independent oracle enumerates those cycles before group closure.
    zero=(0,)*(h+1);dist={zero:Q(0)};todo=[(Q(0),zero)]
    while todo:
        v,g=heappop(todo)
        if v!=dist[g]:continue
        if not any(g[:-1]) and v<g[-1]:return True
        for a,c in local.items():
            q=tuple((x+y)%d for x,y in zip(a,g));w=v+c
            if w<d-1 and (q not in dist or w<dist[q]):dist[q]=w;heappush(todo,(w,q))
    return False

rng=Random(734);checks=cuts=0
for _ in range(160):
    n=rng.randrange(2,6);E=[e for e in combinations(range(n),2) if rng.randrange(2)];B=chart(graph(n,E));r=len(B['target']);B=chart(graph(n,E),tuple(rng.randrange(3) for _ in range(r)));b=crt_base(B);h=rng.randrange(min(3,r)+1);K=tuple(tuple(6*rng.randrange(-2,3) for i in range(r)) for j in range(h));z=tuple(Q(rng.randrange(-4,5),4) for _ in range(h));d=rng.randrange(2,8)
    R=divisor_separator(B,b,K,z,d,cap=100000);want=oracle(B,b,K,z,d);assert R['status']!='UNRESOLVED' and (R['status']=='CUT')==want
    if want:assert verify_divisor_cut(B,b,K,z,R);cuts+=1
    checks+=1
print('independent divisor comparisons',checks,'cuts',cuts,flush=True)
# Strict arithmetic gain in an actual square-period chart.
n=10;E=[(i,(i+1)%n) for i in range(n)]+[(i,i+5) for i in range(5)];B=chart(graph(n,E));b,K=integer_chart(B);z=(Q(1,2),);t=tuple(a+z[0]*c for a,c in zip(b,K[0]));assert rounded_separator(B,t)['status']=='PASS';R=divisor_separator(B,b,K,z,6);assert R['status']=='CUT' and R['normal']==(1,) and R['bound']==0 and verify_divisor_cut(B,b,K,z,R)
print('Mobius strict strengthening',t,R['normal'],R['bound'],R['states'],flush=True)
# Strictly necessary combination of walks in two disconnected components.
E=[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+1)%11) for i in range(11)];B=chart(graph(16,E));b=(3,3);K=((-6,-6),(0,-12));z=(Q(0),Q(-1,2));R=divisor_separator(B,b,K,z,6)
assert R['status']=='CUT' and len(R['walks'])==2 and R['normal']==(-1,-1) and R['bound']==0 and verify_divisor_cut(B,b,K,z,R)
for n,b1,K1 in [(5,(3,),((-6,),(0,))),(11,(3,),((-6,),(-12,)))]:
    H=chart(graph(n,[(i,(i+1)%n) for i in range(n)]));assert divisor_separator(H,b1,K1,z,6)['status']=='PASS'
assert rounded_separator(B,(3,9))['status']=='PASS'
assert not verify_divisor_cut(B,b,K,z,dict(R,bound=-1))
assert divisor_separator(B,b,K,z,6,cap=1)['status']=='UNRESOLVED'
print('joint disconnected cut',R['normal'],R['bound'],'walks',len(R['walks']),'states',R['states'],flush=True)
print('all exact divisor assertions passed',flush=True)
