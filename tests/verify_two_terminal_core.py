#!/usr/bin/env python3
"""Exact source-discovered residual-core compiler checks.

Independent small oracles enumerate every edge subset. For the 46-vertex
non-SP example, also compute an independent integer Kirchhoff determinant.
"""
from __future__ import annotations
import json,random,sys,itertools
from pathlib import Path
import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"src"))
from two_terminal import (
    Graph,edge,graph_series,graph_parallel,poly_leaf,poly_series,poly_parallel,
    brute_partition,k4,diamond_graph,diamond_poly,diamond_tree,
    compile_graph_interface
)


def independent_tree_count(g):
    n=g.n
    L=sp.zeros(n-1)
    for u,v,w,c in g.edges:
        if u<n-1:L[u,u]+=w
        if v<n-1:L[v,v]+=w
        if u<n-1 and v<n-1:
            L[u,v]-=w;L[v,u]-=w
    return int(L.det(method="domain-ge"))


def verify():
    rng=random.Random(5250)
    result={"random_source_graphs":0,"residual_core":{}}
    for _ in range(80):
        w=rng.randrange(1,4);cost=rng.randrange(1,3)
        g=edge(w,cost)
        for j in range(rng.randrange(1,11)):
            e=edge(rng.randrange(1,4),rng.randrange(1,3))
            g=graph_series(g,e) if rng.getrandbits(1) else graph_parallel(g,e)
        oracle=brute_partition(g)
        for q in (None,0,1,2,5):
            r,meta=compile_graph_interface(g,q)
            if q is None:assert r==oracle
            else:assert (r.c,r.d)==(oracle.c.evaluate(q,1),oracle.d.evaluate(q,1))
            assert meta["residual_edges"]==1
        result["random_source_graphs"]+=1
    # Fully arbitrary small multigraphs, including non-SP residual cores,
    # parallel labeled edges, isolated vertices, and disconnected terminals.
    pairs_rng=random.Random(155)
    result["random_arbitrary_graphs"]=0
    for _ in range(100):
        n=pairs_rng.randint(3,7)
        pairs=list(itertools.combinations(range(n),2))
        edge_count=pairs_rng.randint(0,12)
        chosen=[]
        for __ in range(edge_count):
            u,v=pairs_rng.choice(pairs)
            chosen.append((u,v,pairs_rng.randint(1,3),pairs_rng.randint(1,3)))
        physical=Graph(n,tuple(chosen),0,1)
        independent=brute_partition(physical)
        reduced,meta=compile_graph_interface(physical)
        assert reduced==independent
        for q in (0,1,2,3):
            specialized,_=compile_graph_interface(physical,q)
            assert specialized.c==independent.c.evaluate(q,1)
            assert specialized.d==independent.d.evaluate(q,1)
        result["random_arbitrary_graphs"]+=1
    K=k4()
    r,meta=compile_graph_interface(K)
    assert r==brute_partition(K) and meta["residual_edges"]==6
    for depth in (0,1,2,3):
        H=diamond_graph(depth)
        composite=graph_parallel(K,H)
        response,stats=compile_graph_interface(composite)
        expected=poly_parallel(brute_partition(K),diamond_poly(depth))
        assert response==expected
        assert stats["residual_edges"]==6 and stats["residual_patterns"]==64
        for q in (0,1,2):
            specialized,meta=compile_graph_interface(composite,q)
            assert specialized.c==expected.c.evaluate(q,1)
            assert specialized.d==expected.d.evaluate(q,1)
        actual_tree=independent_tree_count(composite)
        expected_tree=24*diamond_tree(depth).tau
        assert actual_tree==expected_tree
        result["residual_core"][str(depth)]={
            "physical_edges":len(composite.edges),
            "physical_vertices":composite.n,
            "core_edges":stats["residual_edges"],
            "core_patterns":stats["residual_patterns"],
            "series_reductions":stats["series_reductions"],
            "parallel_reductions":stats["parallel_reductions"],
            "tree_count":actual_tree,
            "independent_integer_determinant_agrees":True}
    return result


if __name__=="__main__":
    print(json.dumps(verify(),sort_keys=True,indent=2))
