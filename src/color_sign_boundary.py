"""Symbolic read-twice anti-modular elimination and acquired sign frames.

A sign is a nonzero element of F3. Each row forbids one value of a sum
of signed private signs. A private sign occurs in at most two distinct
rows. Exterior targets may be arbitrary affine forms. The resulting
failure guard for a connected component is one affine conjunction.
"""
from collections import deque
from itertools import product
from operator import index
import networkx as nx
from color_affine_boundary import (Form, Guard, scale, coeff, fixed_guard,
    canonical_guard, guarded_solve, reduce_equations)

SIGNS=(1,2)


def total(forms):
    a=Form.const(0)
    for f in forms:a=a+f
    return a


def edge(u,v):return (min(u,v),max(u,v))


def incidence_graph(rows,targets):
    """Each private column may occur at most twice. Subdivide only
    parallel edges; use a slack unary row for a single occurrence.
    Return simple graph, incidence coefficients, targets, original lifts.
    """
    rows=tuple(tuple((index(i),index(a)%3) for i,a in r) for r in rows)
    targets=list(targets)
    if len(rows)!=len(targets):raise ValueError('row count')
    occ={}
    for v,R in enumerate(rows):
        if len({i for i,a in R})!=len(R):raise ValueError('combine repeated row coefficients first')
        for i,a in R:
            if i<0 or not a:raise ValueError('sign incidence')
            occ.setdefault(i,[]).append((v,a))
    if any(len(L)>2 for L in occ.values()):raise ValueError('not private read twice')
    G=nx.Graph();G.add_nodes_from(range(len(rows)));A={};lift={}
    def add(u,v,a,b):
        assert u!=v and not G.has_edge(u,v)
        G.add_edge(u,v);A[u,v]=a;A[v,u]=b
        return edge(u,v)
    def new():
        v=len(targets);targets.append(Form.const(0));G.add_node(v);return v
    for i,L in occ.items():
        u,a=L[0]
        if len(L)==1:
            v=new();lift[i]=add(u,v,a,1)
        else:
            v,b=L[1]
            if G.has_edge(u,v):
                w=new();lift[i]=add(u,w,a,1);add(w,v,1,b)
            else:lift[i]=add(u,v,a,b)
    return G,A,tuple(targets),lift


def rooted_blocks(G):
    """Block/vertex incidence forest, rooted at one vertex per component."""
    B={};T=nx.Graph();T.add_nodes_from(G)
    for i,E in enumerate(nx.biconnected_component_edges(G),len(G)):
        K=nx.Graph();K.add_edges_from(E);B[i]=K
        T.add_edges_from((i,v) for v in K)
    parent={};children={v:[] for v in T};order=[];roots=[]
    for v in G:
        if v in parent:continue
        roots.append(v);parent[v]=None;Q=deque([v])
        while Q:
            u=Q.popleft();order.append(u)
            for w in T[u]:
                if w==parent[u]:continue
                assert w not in parent
                parent[w]=u;children[u].append(w);Q.append(w)
    return B,parent,children,order,roots


def cycle(B,root):
    C=[root];prev=None
    while True:
        v=next(u for u in sorted(B[C[-1]]) if u!=prev)
        if v==root:break
        prev=C[-1];C.append(v)
    assert len(C)==len(B)
    return C


def cycle_rigid(B,A,root):
    C=cycle(B,root);transport=1
    for i in range(1,len(C)):
        v=C[i];transport=transport*A[v,C[i-1]]*A[v,C[(i+1)%len(C)]]%3
    return (A[root,C[1]]+A[root,C[-1]]*transport)%3==0


def compile_boundary(rows,targets):
    """For all exterior assignments, every returned guard is exactly
    nonextendibility of its connected component (not a relaxation).
    """
    G,A,T,lift=incidence_graph(rows,targets)
    B,P,C,O,R=rooted_blocks(G);msg={};out=[]
    for u in reversed(O):
        if u not in B:
            S=[msg[v] for v in C[u]];h=Guard().meet(*(g for g,_ in S));c=T[u]-total(f for _,f in S)
            if P[u] is None:out.append(h.meet(tests=((c,False),)))
            else:msg[u]=(h,c)
        else:
            K=B[u];v=P[u]
            if K.number_of_edges()==1:
                w=C[u][0];g,c=msg[w]
                msg[u]=(g.meet(tests=((c,True),)),scale(c,-A[v,w]*A[w,v]))
            elif all(K.degree(w)==2 for w in K) and cycle_rigid(K,A,v):
                S=[msg[w] for w in C[u]]
                msg[u]=(Guard().meet(*(g for g,_ in S),tests=tuple((c,False) for _,c in S)),Form.const(0))
            else:
                msg[u]=(Guard(possible=False),Form.const(0))
    return tuple(q for g in out if (q:=canonical_guard(g)).possible)


def merge(*D):
    out={}
    for d in D:
        assert not (out.keys() & d.keys())
        out.update(d)
    return out


def cycle_response(B,A,root,accept):
    """All attainable contributions at root; retain one actual witness
    per value. accept(v, sum) returns a child-block witness or None.
    """
    C=cycle(B,root);out={}
    for s in SIGNS:
        D={s:{edge(C[0],C[1]):s}}
        for i in range(1,len(C)):
            v=C[i];p=C[i-1];w=C[(i+1)%len(C)];N={}
            for a,U in D.items():
                for b in SIGNS:
                    z=accept(v,(A[v,p]*a+A[v,w]*b)%3)
                    if z is not None and b not in N:
                        N[b]=merge(U,z,{edge(v,w):b})
            D=N
        for b,U in D.items():out.setdefault((A[root,C[1]]*s+A[root,C[-1]]*b)%3,U)
    return out


def good_block(B,A,c):
    """Construct a sign assignment for a 2-connected NONCYCLE block
    with arbitrary signed incidences and arbitrary target at each vertex.
    Use a cycle plus an ear connecting two distinct cycle roots.
    """
    C=nx.cycle_basis(B)[0];S=set(C)
    Cedges={edge(u,v) for u,v in zip(C,C[1:]+C[:1])}
    ear=None
    for u,v in B.edges:
        if u in S and v in S and edge(u,v) not in Cedges:
            ear=[u,v];break
    if ear is None:
        for W in nx.connected_components(B.subgraph(set(B)-S)):
            attachments=sorted({u for w in W for u in B[w] if u in S})
            assert len(attachments)>=2
            a,b=attachments[:2]
            J=B.subgraph(set(W)|{a,b}).copy()
            if J.has_edge(a,b):J.remove_edge(a,b)
            ear=nx.shortest_path(J,a,b)
            break
    assert ear is not None
    a,b=ear[0],ear[-1];special=edge(ear[0],ear[1]);P={v:None for v in C};O=list(C)
    # Include the ear except its first edge in a forest rooted at the cycle.
    for i in range(len(ear)-2,0,-1):P[ear[i]]=ear[i+1];O.append(ear[i])
    for v in O:
        for w in B[v]:
            if w not in P:P[w]=v;O.append(w)
    assert len(P)==len(B)
    forest={edge(v,u) for v,u in P.items() if u is not None}
    assert special not in forest|Cedges
    allE={edge(u,v) for u,v in B.edges}
    fixed={e:1 for e in allE-Cedges-forest-{special}}
    for s in SIGNS:
        D=dict(fixed);D[special]=s
        for v in reversed(O):
            u=P[v]
            if u is None:continue
            partial=sum(A[v,w]*D[edge(v,w)] for w in B[v] if w!=u)%3
            D[edge(u,v)]=next(t for t in SIGNS if (partial+A[v,u]*t)%3!=c[v])
        eff={v:(c[v]-sum(A[v,w]*D[edge(v,w)] for w in B[v] if edge(v,w) not in Cedges))%3 for v in C}
        if not eff[a]:continue
        K=nx.Graph();K.add_edges_from(Cedges)
        Q=cycle_response(K,A,a,lambda v,z:{} if z!=eff[v] else None)
        z=next(z for z in Q if z!=eff[a]);D=merge(D,Q[z])
        assert set(D)==allE and all(sum(A[v,w]*D[edge(v,w)] for w in B[v])%3!=c[v] for v in B)
        return D
    raise AssertionError('ear must give a nonzero effective target')


def lift_boundary(rows,targets,values):
    """Construct an actual lift, or None iff a component rejects.
    A good block supplies two distinct actual contributions, sufficient
    for every downstream inequality. Other blocks use at most 3 states.
    """
    G,A,T,L=incidence_graph(rows,targets);c=[f.eval(values) for f in T]
    B,P,C,O,R=rooted_blocks(G);D={};out={}
    for u in reversed(O):
        if u not in B:
            S={0:{}}
            for v in C[u]:
                N={}
                for a,U in S.items():
                    for b,V in D[v].items():N.setdefault((a+b)%3,merge(U,V))
                S=N
            if P[u] is None:
                q=next((U for a,U in S.items() if a!=c[u]),None)
                if q is None:return None
                out=merge(out,q)
            else:D[u]=S
        else:
            K=B[u];v=P[u]
            def accept(w,z):return next((U for a,U in D[w].items() if (a+z)%3!=c[w]),None)
            if K.number_of_edges()==1:
                w=C[u][0];S={}
                for s in SIGNS:
                    U=accept(w,A[w,v]*s%3)
                    if U is not None:S[A[v,w]*s%3]=merge(U,{edge(v,w):s})
            elif all(K.degree(w)==2 for w in K):S=cycle_response(K,A,v,accept)
            else:
                # Fix one attained child-sum at each internal vertex.
                # Good-block feasibility for every target gives two distinct
                # actual parent contributions even under these stronger choices.
                target={v:0};child=[]
                for w in C[u]:
                    b=next(iter(D[w]));target[w]=(c[w]-b)%3;child.append(D[w][b])
                S={}
                for _ in range(2):
                    M=good_block(K,A,target)
                    z=sum(A[v,w]*M[edge(v,w)] for w in K[v])%3
                    assert z not in S
                    S[z]=merge(M,*child);target[v]=z
            assert S;D[u]=S
    ans={i:out[e] for i,e in L.items()}
    assert all(sum(a*ans[i] for i,a in row)%3!=f.eval(values) for row,f in zip(rows,targets))
    return ans


class Frame:
    """Acquire an affine coordinate frame from actual unconditional
    nonzero tests. Independent private linear parts are chosen greedily;
    arbitrary unused directions are completed by coordinate forms.
    """
    def __init__(self,guards,variables):
        self.variables=tuple(sorted(variables));I=self.variables;n=len(I);self.n=n
        self.pos={v:i for i,v in enumerate(I)};base=[];piv={};picked=[]
        def row(f):return [coeff(f,v) for v in I]
        def reduce(v):
            v=list(v);z=[0]*len(base)
            for i,(r,c) in sorted(piv.items()):
                a=v[i]
                if a:
                    v=[(b-a*t)%3 for b,t in zip(v,r)]
                    for j,b in enumerate(c):z[j]=(z[j]+a*b)%3
            return v,z
        def add(f):
            v,z=reduce(row(f));i=next((j for j,a in enumerate(v) if a),None)
            if i is None:return False
            a=v[i];piv[i]=([a*b%3 for b in v],tuple(-a*b%3 for b in z)+(a,));base.append(f);return True
        for j,g in enumerate(guards):
            if g.possible and len(g.tests)==1 and not g.tests[0][1] and add(g.tests[0][0]):picked.append(j)
        self.signs=len(base);self.picked=tuple(picked)
        for v in I:add(Form.var(v))
        assert len(base)==n;self.base=tuple(base)
        self.shifts=tuple(Form((j,c) for j,c in f.terms if j not in self.pos) for f in base)
        self._reduce=reduce;self._row=row
        # Fresh IDs do not collide with actual exterior coordinates.
        occupied=set(I)|{j for g in guards for f,_ in g.tests for j,_ in f.terms if j>=0}
        start=max(occupied,default=-1)+1;self.ids=tuple(range(start,start+n))
    def rewrite(self,f):
        v,z=self._reduce(self._row(f));assert not any(v)
        out=Form((j,c) for j,c in f.terms if j not in self.pos)
        for i,a in enumerate(z):
            if a:out=out+scale(Form.var(self.ids[i])-self.shifts[i],a)
        return out
    def lift(self,z):
        # Original private coordinates are uniquely determined by the frame.
        return {v:self.rewrite(Form.var(v)).eval(z) for v in self.variables}


def project_frame(guards,variables):
    """Use only the acquired sign coordinates private to unconditional
    affine exclusions and occurring at most twice outside the frame.
    Preserve arbitrary other guards in the new coordinate system.
    """
    guards=tuple(g for g in guards if g.possible);F=Frame(guards,variables)
    simple=[];other=[]
    for j,g in enumerate(guards):
        if j in F.picked:continue
        q=Guard(((F.rewrite(f),nz) for f,nz in g.tests),g.possible)
        if not q.possible:continue
        if len(q.tests)==1 and not q.tests[0][1]:simple.append(q.tests[0][0])
        else:other.append(q)
    private=set(F.ids[:F.signs])
    private={i for i in private if sum(bool(coeff(f,i)) for f in simple)<=2 and
        not any(coeff(f,i) for g in other for f,nz in g.tests)}
    rows=[];targets=[]
    for f in simple:
        r=tuple((i,a) for i,a in f.terms if i in private)
        if not r:other.append(Guard(((f,False),)));continue
        rows.append(r);targets.append(-Form((i,a) for i,a in f.terms if i not in private))
    other.extend(compile_boundary(rows,targets))
    other.extend(Guard(((Form.var(i),False),)) for i in F.ids[:F.signs] if i not in private)
    return F,tuple(sorted(private)),tuple(rows),tuple(targets),tuple(other)


def solve_framed(guards,variables,values=None,projection_cap=1024,search_cap=None):
    """Exact preprocessing, then the existing arbitrary-guard solver.
    Frame selection is polynomial and heuristic, not a universal width bound.
    """
    values={} if values is None else dict(values)
    variables=tuple(variables)
    if set(variables)&set(values):raise ValueError("fixed and private coordinates must be disjoint")
    source=tuple(fixed_guard(g,values) for g in guards)
    if any(i>=0 and i not in variables for g in source for f,_ in g.tests for i,_ in f.terms):raise ValueError("unbound exterior coordinate")
    F,private,rows,targets,G=project_frame(source,variables)
    rest=tuple(i for i in F.ids if i not in private)
    R=guarded_solve(G,rest,{},projection_cap,search_cap)
    R.update(frame_signs=F.signs,sign_eliminated=len(private),frame_residual=len(rest),frame_guards=len(G))
    if R['status']!='SAT':return R
    z=dict(R['witness']);s=lift_boundary(rows,targets,z);assert s is not None
    for i in private:z[i]=s.get(i,1)
    w=F.lift(z);assert all(not g.eval(values|w) for g in guards)
    R['witness']=w;return R


def solve_graph_framed(n,edges,projection_cap=1024,search_cap=None):
    from color_affine_boundary import compile_graph,lift_region
    G,A,values,I,components,guards,_=compile_graph(n,edges)
    H=tuple(Guard(((Form.var(v)-Form.var(u)-A[u,v],False),)) for u,v in G.edges if u in I and v in I)
    R=solve_framed(guards+H,I,values,projection_cap,search_cap);R['core']=len(I)
    if R['status']!='SAT':return R
    x=R['witness']
    for V in components:
        q=lift_region(G,A,V,x);assert q is not None;x.update(q)
    assert len(x)==n and all(x[v]!=(x[u]+A[u,v].eval(x))%3 for u,v in G.edges)
    R['witness']=tuple(x[i] for i in range(n));return R
