#!/usr/bin/env python3
"""Exact two-terminal graph partition algebra, with independent small graph oracles.

C(q,v) tracks subsets connecting the terminals with q for each free component.
D(q,v) tracks subsets separating the terminals with q for each free component.
The same typed source grammar can be interpreted in the Tutte, tree/forest,
percolation, Ising, shortest-path, or dual-number coefficient algebra.
"""
from __future__ import annotations
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations


@dataclass(frozen=True)
class Pair:
    c: object
    d: object

    def series(self, b, q):
        return Pair(self.c*b.c,
                    self.c*b.d+self.d*b.c+q*self.d*b.d)

    def parallel(self, b):
        return Pair(self.c*b.c+self.c*b.d+self.d*b.c, self.d*b.d)

    def total(self,q):
        return q*self.c+q*q*self.d

    def percolation(self):
        return Fraction(self.c,self.c+self.d)

    def ising(self):
        return Fraction(self.c,self.c+2*self.d)


@dataclass(frozen=True)
class Poly:
    """Sparse integer polynomial: tuples (degree q, degree z, coefficient)."""
    terms: tuple[tuple[int,int,int],...]

    @staticmethod
    def fromdict(d):
        return Poly(tuple(sorted((i,j,c) for (i,j),c in d.items() if c)))

    @staticmethod
    def one():
        return Poly(((0,0,1),))

    @staticmethod
    def zero():
        return Poly(())

    @staticmethod
    def monomial(q=0,z=0,c=1):
        return Poly.fromdict({(q,z):c})

    def __add__(self,b):
        out=defaultdict(int)
        for i,j,c in self.terms:out[i,j]+=c
        for i,j,c in b.terms:out[i,j]+=c
        return Poly.fromdict(out)

    def __mul__(self,b):
        out=defaultdict(int)
        for i,j,c in self.terms:
            for ii,jj,d in b.terms:out[i+ii,j+jj]+=c*d
        return Poly.fromdict(out)

    def evaluate(self,q,z):
        return sum(c*pow(q,i)*pow(z,j) for i,j,c in self.terms)

    def evaluate_q(self,q):
        d=defaultdict(int)
        for i,j,c in self.terms:d[j]+=c*pow(q,i)
        return dict(d)

    def coefficient(self,q,z):
        return sum(c for i,j,c in self.terms if i==q and j==z)


def poly_leaf(weight=1,cost=1):
    assert weight>0 and cost>0
    return Pair(Poly.monomial(z=cost,c=weight),Poly.one())


def poly_series(a,b):
    return a.series(b,Poly.monomial(q=1))


def poly_parallel(a,b):
    return a.parallel(b)


@dataclass(frozen=True)
class TreePair:
    tau: object
    forest: object

    def series(self,b):
        return TreePair(self.tau*b.tau, self.tau*b.forest+self.forest*b.tau)

    def parallel(self,b):
        return TreePair(self.tau*b.forest+self.forest*b.tau,self.forest*b.forest)

    def dual(self):
        return TreePair(self.forest,self.tau)

    def resistance(self):
        return Fraction(self.forest,self.tau)


@dataclass(frozen=True)
class PathPair:
    length: int
    count: int

    def series(self,b):
        return PathPair(self.length+b.length,self.count*b.count)

    def parallel(self,b):
        if self.length<b.length:return self
        if b.length<self.length:return b
        return PathPair(self.length,self.count+b.count)


@dataclass(frozen=True)
class Graph:
    n:int
    edges:tuple[tuple[int,int,int,int],...]
    s:int
    t:int

    def __post_init__(self):
        assert self.n>=2 and self.s!=self.t
        assert 0<=self.s<self.n and 0<=self.t<self.n
        assert all(0<=u<self.n and 0<=v<self.n and u!=v and
                   weight>0 and cost>0
                   for u,v,weight,cost in self.edges)


def edge(weight=1,cost=1):
    return Graph(2,((0,1,weight,cost),),0,1)


def graph_series(a:Graph,b:Graph):
    mapping={b.s:a.t};next_id=a.n
    for i in range(b.n):
        if i!=b.s:
            mapping[i]=next_id
            next_id+=1
    return Graph(a.n+b.n-1,
                 a.edges+tuple((mapping[u],mapping[v],w,c)
                               for u,v,w,c in b.edges),
                 a.s,mapping[b.t])


def graph_parallel(a:Graph,b:Graph):
    mapping={b.s:a.s,b.t:a.t};next_id=a.n
    for i in range(b.n):
        if i not in mapping:
            mapping[i]=next_id
            next_id+=1
    return Graph(a.n+b.n-2,
                 a.edges+tuple((mapping[u],mapping[v],w,c)
                               for u,v,w,c in b.edges),a.s,a.t)


def brute_partition(g:Graph):
    """Independent exhaustive subset oracle, only for small explicit inputs."""
    assert len(g.edges)<=20
    C=defaultdict(int);D=defaultdict(int)
    for mask in range(1<<len(g.edges)):
        parent=list(range(g.n));weight=1;cost=0
        def root(a):
            while parent[a]!=a:a=parent[a]
            return a
        for i,(u,v,w,l) in enumerate(g.edges):
            if (mask>>i)&1:
                a,b=root(u),root(v)
                if a!=b:parent[a]=b
                weight*=w;cost+=l
        components=len({root(i) for i in range(g.n)})
        connected=root(g.s)==root(g.t)
        free=components-(1 if connected else 2)
        assert free>=0
        (C if connected else D)[free,cost]+=weight
    return Pair(Poly.fromdict(C),Poly.fromdict(D))


def brute_tree(g):
    p=brute_partition(g)
    return TreePair(p.c.coefficient(0,g.n-1),p.d.coefficient(0,g.n-2))


def diamond_graph(depth,weight=1):
    g=edge(weight)
    for _ in range(depth):
        x=graph_series(g,g)
        g=graph_parallel(x,x)
    return g


def diamond_poly(depth,weight=1):
    p=poly_leaf(weight)
    for _ in range(depth):
        x=poly_series(p,p)
        p=poly_parallel(x,x)
    return p


def diamond_tree(depth,weight=1,mod=None):
    a=TreePair(weight,1)
    for _ in range(depth):
        t=a.series(a)
        a=t.parallel(t)
        if mod is not None:a=TreePair(a.tau%mod,a.forest%mod)
    return a


def diamond_partition_at(depth,q,weight=1,mod=None):
    a=Pair(weight,1)
    for _ in range(depth):
        t=a.series(a,q)
        a=t.parallel(t)
        if mod is not None:a=Pair(a.c%mod,a.d%mod)
    return a


def diamond_path(depth):
    p=PathPair(1,1)
    for _ in range(depth):
        t=p.series(p)
        p=t.parallel(t)
    return p


def k4():
    return Graph(4,tuple((u,v,1,1) for u,v in combinations(range(4),2)),0,1)


def path_graph(length):
    assert length>=1
    return Graph(length+1,tuple((i,i+1,1,1) for i in range(length)),
                 0,length)


def ising_diamond_correlation(depth):
    r=Fraction(1,3)
    for _ in range(depth):
        r=2*r*r/(1+r**4)
    return r


def percolation_diamond_connectivity(depth):
    p=Fraction(1,2)
    for _ in range(depth):
        p=2*p*p-p**4
    return p


def ising_upper_bound(depth):
    return Fraction(1,2)*Fraction(2,3)**(2**depth)


@dataclass(frozen=True)
class Jet:
    """Exact truncated coefficient r + epsilon*d, epsilon**2=0."""
    real:int
    tangent:int

    def __add__(self,b):
        if isinstance(b,int):b=Jet(b,0)
        return Jet(self.real+b.real,self.tangent+b.tangent)

    __radd__=__add__

    def __mul__(self,b):
        if isinstance(b,int):b=Jet(b,0)
        return Jet(self.real*b.real,
                   self.tangent*b.real+self.real*b.tangent)

    __rmul__=__mul__

    def mod(self,p):
        return Jet(self.real%p,self.tangent%p)


def marked_diamond_tree(depth,mod=None):
    """Tag exactly one physical leaf in a reused diamond expression DAG."""
    normal=TreePair(Jet(1,0),Jet(1,0))
    marked=TreePair(Jet(1,1),Jet(1,0))
    for _ in range(depth):
        marked=marked.series(normal).parallel(normal.series(normal))
        t=normal.series(normal)
        normal=t.parallel(t)
        if mod is not None:
            marked=TreePair(marked.tau.mod(mod),marked.forest.mod(mod))
            normal=TreePair(normal.tau.mod(mod),normal.forest.mod(mod))
    return marked


def k4_attachment_obstruction(target:int):
    return {"target":target,"possible_under_necessary_divisibility":target%8==0,
            "divisor":8,"equation":"tau(K4 parallel H)=16 F_H+8 tau_H"}


def compile_graph_interface(g:Graph,q=None,max_core_edges:int=22):
    """Acquire a two-port grammar by reducing actual graph connections.

    Series and parallel reductions preserve full two-terminal responses. The
    final skeleton carries one independently represented two-port block per
    residual edge. Enumerating core connectivity choices is complete because
    source blocks have disjoint interiors. This is exponential in the *core*
    edge count, not claimed polynomial for arbitrary source graphs.

    If q=None, return a full integer polynomial response in q and z; if q is
    an integer, return its specialized integer boundary response.
    """
    polynomial=q is None
    Q=Poly.monomial(q=1) if polynomial else q
    one=Poly.one() if polynomial else 1
    zero=Poly.zero() if polynomial else 0
    def leaf(w,c):
        return poly_leaf(w,c) if polynomial else Pair(w,1)
    live=set(range(g.n))
    edges=[(u,v,leaf(w,c)) for u,v,w,c in g.edges]
    stats={"original_edges":len(edges),"parallel_reductions":0,
           "series_reductions":0}
    while True:
        grouped={}
        for u,v,p in edges:
            key=tuple(sorted((u,v)))
            if key in grouped:
                grouped[key]=grouped[key].parallel(p)
                stats["parallel_reductions"]+=1
            else:
                grouped[key]=p
        if len(grouped)<len(edges):
            edges=[(u,v,p) for (u,v),p in grouped.items()]
            continue
        incidence={i:[] for i in live}
        for i,(u,v,p) in enumerate(edges):
            incidence[u].append(i)
            incidence[v].append(i)
        found=None
        for mid in sorted(live):
            if mid not in (g.s,g.t) and len(incidence[mid])==2:
                i,j=incidence[mid]
                u=edges[i][0] if edges[i][1]==mid else edges[i][1]
                v=edges[j][0] if edges[j][1]==mid else edges[j][1]
                if u!=v:
                    found=(mid,i,j,u,v)
                    break
        if found is None:
            break
        mid,i,j,u,v=found
        p=edges[i][2].series(edges[j][2],Q)
        edges=[e for k,e in enumerate(edges) if k not in (i,j)]
        edges.append((u,v,p))
        live.remove(mid)
        stats["series_reductions"]+=1
    r=len(edges)
    if r>max_core_edges:
        raise ValueError("Irreducible core exceeds explicit enumeration budget")
    vertices=sorted(live)
    index={v:i for i,v in enumerate(vertices)}
    C,D=zero,zero
    for mask in range(1<<r):
        parent=list(range(len(vertices)))
        def root(x):
            while parent[x]!=x:
                x=parent[x]
            return x
        weight=one
        for j,(u,v,p) in enumerate(edges):
            if mask>>j&1:
                weight=weight*p.c
                a,b=root(index[u]),root(index[v])
                if a!=b:
                    parent[a]=b
            else:
                weight=weight*p.d
        components=len({root(i) for i in range(len(vertices))})
        connected=root(index[g.s])==root(index[g.t])
        free=components-(1 if connected else 2)
        assert free>=0
        for _ in range(free):
            weight=weight*Q
        if connected:
            C=C+weight
        else:
            D=D+weight
    stats.update(residual_edges=r,residual_vertices=len(live),
                 residual_patterns=1<<r)
    return Pair(C,D),stats
