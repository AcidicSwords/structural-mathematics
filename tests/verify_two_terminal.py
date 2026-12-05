#!/usr/bin/env python3
"""Independent exact tests for the two-terminal transfer algebra.

The independent oracle enumerates physical edge subsets; a second oracle sums
over actual spin assignments. The succinct diamond is never expanded at
large depth. Python assertions must remain enabled.
"""
from __future__ import annotations
import json
import random
import sys
from fractions import Fraction
from heapq import heappop,heappush
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"src"))
from two_terminal import (
    Pair,Graph,TreePair,edge,poly_leaf,poly_series,poly_parallel,brute_partition,
    brute_tree,k4,path_graph,graph_series,graph_parallel,diamond_graph,
    diamond_poly,diamond_tree,diamond_partition_at,diamond_path,
    ising_diamond_correlation,percolation_diamond_connectivity,ising_upper_bound,
    marked_diamond_tree,k4_attachment_obstruction
)


def random_network(rng,n):
    w=rng.randint(1,3);cost=rng.randint(1,3)
    poly=poly_leaf(w,cost);g=edge(w,cost)
    for _ in range(n-1):
        w=rng.randint(1,3);cost=rng.randint(1,3)
        x=poly_leaf(w,cost);h=edge(w,cost)
        if rng.randrange(2):
            poly=poly_series(poly,x);g=graph_series(g,h)
        else:
            poly=poly_parallel(poly,x);g=graph_parallel(g,h)
    return poly,g


def explicit_ising(g):
    """Fix each terminal spin, sum actual internal spin assignments."""
    assert g.n<=12
    inner=[i for i in range(g.n) if i not in (g.s,g.t)]
    values=[]
    for opposite in (False,True):
        total=0
        for mask in range(1<<len(inner)):
            spin=[0]*g.n
            spin[g.s]=1;spin[g.t]=-1 if opposite else 1
            for j,v in enumerate(inner):spin[v]=1 if mask>>j&1 else -1
            weight=1
            for u,v,w,cost in g.edges:
                if spin[u]==spin[v]:weight*=1+w
            total+=weight
        values.append(total)
    return tuple(values)


def shortest_oracle(g):
    adj=[[] for _ in range(g.n)]
    for u,v,w,c in g.edges:
        adj[u].append((v,c));adj[v].append((u,c))
    d=[10**20]*g.n;n=[0]*g.n
    d[g.s]=0;n[g.s]=1
    todo=[(0,g.s)]
    while todo:
        cost,u=heappop(todo)
        if cost!=d[u]:continue
        for v,w in adj[u]:
            nxt=cost+w
            if nxt<d[v]:
                d[v]=nxt;n[v]=n[u];heappush(todo,(nxt,v))
            elif nxt==d[v]:
                n[v]+=n[u]
    return d[g.t],n[g.t]


def verify():
    rng=random.Random(121)
    evidence={"random_series_parallel":0,"non_series_parallel_compositions":0,
              "diamond":{},"k4":{},"context_probes":{},"jet":{},"depth20":{}}
    for _ in range(80):
        pp,g=random_network(rng,rng.randint(1,11))
        oracle=brute_partition(g)
        assert pp==oracle
        assert pp.c.evaluate(1,1)+pp.d.evaluate(1,1)==__import__("math").prod(
            1+w for u,v,w,cost in g.edges)
        evidence["random_series_parallel"]+=1
    K=k4();base=brute_tree(K)
    assert base==TreePair(16,8)
    assert base.resistance()==Fraction(1,2)
    witness=graph_parallel(K,path_graph(7))
    assert brute_tree(witness).tau==120
    assert k4_attachment_obstruction(121)["possible_under_necessary_divisibility"] is False
    evidence["k4"]={"trees":16,"separating_forests":8,"resistance":"1/2",
                    "forbidden_target":121,"attained_target":120,
                    "attaining_attachment":"path with 7 unit edges"}
    for q in (0,1,2,3,5):
        source=brute_partition(K)
        c,d=source.c.evaluate(q,1),source.d.evaluate(q,1)
        measures=[brute_partition(graph_parallel(K,edge(j))).c.evaluate(q,1)
                  for j in (1,2)]
        assert (2*measures[0]-measures[1],2*measures[1]-3*measures[0])==(c,d)
        evidence["context_probes"][str(q)]=measures
    for _ in range(22):
        source,sub=random_network(rng,rng.randint(1,6))
        Kp=brute_partition(K)
        for join,combine in (
            (graph_series,poly_series),(graph_parallel,poly_parallel)):
            assert brute_partition(join(K,sub))==combine(Kp,source)
            evidence["non_series_parallel_compositions"]+=1
    pendant=Graph(5,K.edges+((2,4,1,1),),0,1)
    assert brute_tree(pendant)==base
    x=brute_partition(K);y=brute_partition(pendant)
    assert (y.c.evaluate(2,1),y.d.evaluate(2,1))==(
        3*x.c.evaluate(2,1),3*x.d.evaluate(2,1))
    evidence["cross_contract"]={"tree_response_unchanged":True,
                                "q2_response_multiplication":3}
    for depth in (0,1,2):
        g=diamond_graph(depth)
        p=diamond_poly(depth)
        assert brute_partition(g)==p
        tp=brute_tree(g)
        assert tp==diamond_tree(depth) and tp.tau==tp.forest
        assert tp.resistance()==1
        b1=p.c.evaluate(1,1);d1=p.d.evaluate(1,1)
        b2=p.c.evaluate(2,1);d2=p.d.evaluate(2,1)
        assert Fraction(b1,b1+d1)==percolation_diamond_connectivity(depth)
        assert Fraction(b2,b2+2*d2)==ising_diamond_correlation(depth)
        assert explicit_ising(g)==(b2+d2,d2)
        length,ways=shortest_oracle(g)
        assert (length,ways)==(diamond_path(depth).length,
                              diamond_path(depth).count)
        profile=p.c.evaluate_q(1)
        assert (min(k for k,v in profile.items() if v),profile[length])==(length,ways)
        evidence["diamond"][str(depth)]={
            "edges":len(g.edges),"trees":tp.tau,"resistance":str(tp.resistance()),
            "shortest_path":[length,ways],
            "percolation":str(Fraction(b1,b1+d1)),
            "ising":str(Fraction(b2,b2+2*d2))}
    for depth in range(5):
        jet=marked_diamond_tree(depth)
        t=diamond_tree(depth)
        prob=Fraction(2*4**depth+1,3*4**depth)
        assert jet.tau.real==t.tau
        assert Fraction(jet.tau.tangent,jet.tau.real)==prob
        evidence["jet"][str(depth)]={"tree_total":jet.tau.real,
                                    "tagged_tree_total":jet.tau.tangent,
                                    "probability":str(prob)}
    mod=1_000_000_007;depth=20
    trees=diamond_tree(depth,mod=mod)
    ex=(4**depth-1)//3
    assert trees.tau==trees.forest==pow(4,ex,mod)
    path=diamond_path(depth)
    assert path.length==2**depth
    assert path.count==2**(2**depth-1)
    q1=diamond_partition_at(depth,1,mod=mod)
    q2=diamond_partition_at(depth,2,mod=mod)
    jet=marked_diamond_tree(depth,mod=mod)
    assert jet.tau.real==trees.tau
    assert jet.tau.tangent==(
        trees.tau*(2*4**depth+1)*pow(3*4**depth,-1,mod))%mod
    assert ising_diamond_correlation(4)>Fraction(1,10**6)
    assert 0<ising_diamond_correlation(5)<Fraction(1,10**6)
    assert ising_diamond_correlation(5)<ising_upper_bound(5)
    evidence["depth20"]={
        "edges":4**depth,"vertices":(2*4**depth+4)//3,
        "tree_count_mod_prime":trees.tau,
        "tagged_tree_count_mod_prime":jet.tau.tangent,
        "shortest_path_length":path.length,
        "shortest_path_count_mod_prime":path.count%mod,
        "q1_partition_residues":[q1.c,q1.d],
        "q2_partition_residues":[q2.c,q2.d],
        "exact_ising_threshold_crossed_at_depth":5,
        "modular_partition_residues_not_probabilities":True}
    return evidence


if __name__=="__main__":
    result=verify()
    print(json.dumps(result,sort_keys=True,indent=2))
