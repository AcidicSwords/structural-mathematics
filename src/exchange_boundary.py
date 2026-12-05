"""Source-directed exchange and color-face reduction for 3-dimensional matching.
Bipartite multigraph: edges are (left,right,color); edge IDs are positional.
No enumeration of matchings in the producer. No claim that a lattice or
fractional membership is an attained integer matching.
"""
from collections import deque
from operator import index
from itertools import combinations
import networkx as nx
from sympy import Matrix, zeros, ilcm
from sympy.matrices.normalforms import hermite_normal_form


def validate(n, edges):
    n=index(n); E=tuple(tuple(map(index,e)) for e in edges)
    if n<0 or any(len(e)!=3 or any(not 0<=a<n for a in e) for e in E):
        raise ValueError('3DM carrier')
    if len(set(E))!=len(E): raise ValueError('duplicate triples')
    return n,E


def optimum(n,E,weights):
    """Maximum-weight perfect matching, including parallel colored edges."""
    if len(E)!=len(weights):raise ValueError('weight arity')
    G=nx.Graph();G.add_nodes_from(range(2*n));best={}
    for i,(u,v,_) in enumerate(E):
        a=index(weights[i]);j=best.get((u,v))
        if j is None or a>weights[j]:best[u,v]=i
    for (u,v),i in best.items():G.add_edge(u,n+v,weight=index(weights[i]))
    M=nx.max_weight_matching(G,maxcardinality=True)
    if len(M)!=n:return None
    out=[None]*n
    for u,v in M:
        if u>=n:u,v=v,u
        out[u]=best[u,v-n]
    assert all(i is not None for i in out)
    return tuple(out)


def is_matching(n,E,M):
    return M is not None and len(M)==n and all(0<=i<len(E) and E[i][0]==u for u,i in enumerate(M)) and len({E[i][1] for i in M})==n


def arcs(n,E,M):
    if not is_matching(n,E,M):raise ValueError('reference not perfect')
    inv={E[i][1]:u for u,i in enumerate(M)}
    return tuple((u,inv[v]) for u,v,_ in E)


def optimal_face(n,E,w,M):
    """Source-bound dual potentials and exact allowed support of optimum face.
    Max objective. Every retained arc is on a tight directed cycle.
    """
    if len(w)!=len(E):raise ValueError('weight arity')
    A=arcs(n,E,M);g=[w[i]-w[M[u]] for i,(u,v) in enumerate(A)]
    h=[0]*n
    for k in range(n):
        changed=False
        for (u,v),a in zip(A,g):
            if h[v]<h[u]+a:h[v]=h[u]+a;changed=True
        if not changed:break
    if any(h[v]<h[u]+a for (u,v),a in zip(A,g)):raise ValueError('reference not optimal')
    H=nx.DiGraph();H.add_nodes_from(range(n));tight=[i for i,((u,v),a) in enumerate(zip(A,g)) if h[v]==h[u]+a]
    H.add_edges_from(A[i] for i in tight)
    part={v:k for k,C in enumerate(nx.strongly_connected_components(H)) for v in C}
    keep=tuple(i for i in tight if part[A[i][0]]==part[A[i][1]])
    return {'matching':tuple(M),'value':sum(w[i] for i in M),'potentials':tuple(h),'support':keep}


def verify_face(n,E,w,R):
    M=R['matching'];h=R['potentials']
    if not is_matching(n,E,M) or len(h)!=n or len(w)!=len(E):return False
    A=arcs(n,E,M);g=[w[i]-w[M[u]] for i,(u,v) in enumerate(A)]
    if any(h[v]<h[u]+a for (u,v),a in zip(A,g)):return False
    H=nx.DiGraph();H.add_nodes_from(range(n));T=[i for i,((u,v),a) in enumerate(zip(A,g)) if h[v]==h[u]+a];H.add_edges_from(A[i] for i in T)
    C={v:k for k,s in enumerate(nx.strongly_connected_components(H)) for v in s}
    return R['value']==sum(w[i] for i in M) and tuple(R['support'])==tuple(i for i in T if C[A[i][0]]==C[A[i][1]])


def counts(n,E,M):
    a=[0]*n
    for i in M:a[E[i][2]]+=1
    return tuple(a)


def color_core(n,edges):
    """Peel simultaneous extremal count equalities, exact with source faces.
    Every removed color has count exactly one in every retained matching.
    Non-extremal residual is unresolved, not a decision or an optimal core.
    """
    n,E=validate(n,edges);active=list(range(len(E)));left=set(range(n));rounds=[];calls=0
    while True:
        F=[E[i] for i in active];M=optimum(n,F,[0]*len(F));calls+=1
        if M is None:return {'status':'UNSAT','reason':'ordinary matching','active':tuple(active),'remaining':tuple(sorted(left)),'rounds':rounds,'calls':calls}
        if not left:
            W=tuple(active[i] for i in M);assert counts(n,E,W)==(1,)*n
            return {'status':'SAT','witness':W,'active':tuple(active),'remaining':(),'rounds':rounds,'calls':calls}
        ranges={};ext={};proofs={}
        for c in sorted(left):
            w=[int(z==c) for _,_,z in F];a=optimum(n,F,w);b=optimum(n,F,[-x for x in w]);calls+=2
            P=optimal_face(n,F,w,a);Q=optimal_face(n,F,[-x for x in w],b);assert verify_face(n,F,w,P) and verify_face(n,F,[-x for x in w],Q)
            hi=P['value'];lo=-Q['value'];ranges[c]=(lo,hi);proofs[c]=(P,Q)
            if hi<1 or lo>1:
                return {'status':'UNSAT','reason':'color range','color':c,'range':(lo,hi),'proofs':proofs,'active':tuple(active),'remaining':tuple(sorted(left)),'rounds':rounds,'calls':calls}
            if hi==1:ext[c]=1
            elif lo==1:ext[c]=-1
        if not ext:return {'status':'OPEN','active':tuple(active),'remaining':tuple(sorted(left)),'rounds':rounds,'ranges':ranges,'calls':calls}
        w=[ext.get(z,0) for _,_,z in F];M=optimum(n,F,w);calls+=1;P=optimal_face(n,F,w,M);assert verify_face(n,F,w,P)
        target=sum(ext.values());record={'active':tuple(active),'colors':tuple(sorted(ext.items())),'ranges':ranges,'proofs':proofs,'face':P};rounds.append(record)
        if P['value']!=target:
            assert P['value']<target
            return {'status':'UNSAT','reason':'incompatible extrema','active':tuple(active),'remaining':tuple(sorted(left)),'rounds':rounds,'calls':calls}
        active=[active[i] for i in P['support']];left-=ext.keys()


def integer_exchange(n,E,M,labels=None):
    """Exact integral lattice of actual matching label differences.
    Return path-defect generators with their closed-walk provenance.
    """
    A=arcs(n,E,M);labels=[tuple(int(i==z) for i in range(n)) for _,_,z in E] if labels is None else [tuple(map(index,x)) for x in labels]
    k=len(labels[0]) if labels else n
    if len(labels)!=len(E) or any(len(v)!=k for v in labels):raise ValueError('label dimension')
    gain=[tuple(a-b for a,b in zip(labels[i],labels[M[u]])) for i,(u,v) in enumerate(A)]
    G=nx.DiGraph();G.add_nodes_from(range(n));G.add_edges_from(A);out=[[] for _ in range(n)];rev=[[] for _ in range(n)]
    for i,(u,v) in enumerate(A):out[u].append((v,i));rev[v].append((u,i))
    generators=[];tags=[];walks=[];components=[]
    for S in nx.strongly_connected_components(G):
        root=min(S);components.append(tuple(sorted(S)))
        def paths(adj,back=False):
            P={root:()};Q=deque([root])
            while Q:
                u=Q.popleft()
                for v,i in adj[u]:
                    if v in S and v not in P:P[v]=((i,)+P[u] if back else P[u]+(i,));Q.append(v)
            assert set(P)==S
            return P
        P=paths(out);Q=paths(rev,True)
        h={v:tuple(sum(gain[i][j] for i in P[v]) for j in range(k)) for v in S}
        for v in S:walks.append((root,P[v]+Q[v]))
        for i,(u,v) in enumerate(A):
            if u in S and v in S:
                z=tuple(a+b-c for a,b,c in zip(h[u],gain[i],h[v]));generators.append(z)
                tags.append((root,P[u]+(i,)+Q[v],P[v]+Q[v]));walks.append((root,P[u]+(i,)+Q[v]))
    B=hermite_normal_form(Matrix(k,len(generators),lambda i,j:generators[j][i]))
    base=tuple(sum(labels[i][j] for i in M) for j in range(k))
    return {'basis':B,'base':base,'generators':tuple(generators),'tags':tuple(tags),'walks':tuple(walks),'components':tuple(components),'arcs':A,'gains':tuple(gain)}


def lattice_test(B,t):
    """Return exact membership or a separating integer linear/modular form."""
    t=Matrix(tuple(map(index,t)));k=B.rows
    if len(t)!=k:raise ValueError('target dimension')
    try:
        if B.cols:c,params=B.gauss_jordan_solve(t);assert not params.rows
        else:
            if any(t):raise ValueError('outside span')
            c=zeros(0,1)
    except ValueError:
        f=next(v for v in B.T.nullspace() if (v.T*t)[0]);m=ilcm(*([1]+[int(a.q) for a in f]));f=tuple(int(m*a) for a in f)
        return {'member':False,'form':f,'modulus':None}
    if all(a.q==1 for a in c):return {'member':True,'coordinates':tuple(map(int,c))}
    j=next(i for i,a in enumerate(c) if a.q!=1);rows=list(B.T.rref()[1]);F=B[rows,:].inv();q=F[j,:];m=int(ilcm(*([1]+[int(a.q) for a in q])));f=[0]*k
    for i,a in zip(rows,q):f[i]=int(m*a)
    assert m>1 and sum(a*b for a,b in zip(f,t))%m
    return {'member':False,'form':tuple(f),'modulus':m}


def binary_insert(piv,x,tag):
    c=tag
    for k,(v,a) in sorted(piv.items(),reverse=True):
        if x>>k&1:x^=v;c^=a
    if not x:return False
    piv[x.bit_length()-1]=(x,c);return True


def binary_coordinates(piv,x):
    c=0
    for k,(v,a) in sorted(piv.items(),reverse=True):
        if x>>k&1:x^=v;c^=a
    return None if x else c


def xor(vs):
    a=0
    for v in vs:a^=v
    return a


def split_walk(A,root,walk):
    stack=[root];P={root:0};edges=[];out=[]
    for i in walk:
        u,v=A[i];assert u==stack[-1]
        if v in P:
            j=P[v];out.append(tuple(edges[j:]+[i]));edges=edges[:j]
            for x in stack[j+1:]:del P[x]
            stack=stack[:j+1]
        else:edges.append(i);P[v]=len(stack);stack.append(v)
    assert stack==[root] and not edges
    return out


def affine_exchange(n,E,M,labels,target):
    """Exact outer syndrome hull and an acquired inner affine chart of
    vertex-disjoint actual alternating cycles. A target in the inner chart
    gives a real matching. A target outside the outer chart is impossible.
    Failure of greedy saturation is only unresolved.
    """
    if len(labels)!=len(E) or any(index(a)<0 for a in labels) or target<0:raise ValueError('binary label')
    k=max([target.bit_length()]+[a.bit_length() for a in labels]);A=arcs(n,E,M);g=[a^labels[M[u]] for a,(u,v) in zip(labels,A)]
    G=nx.DiGraph();G.add_nodes_from(range(n));G.add_edges_from(A);out=[[] for _ in range(n)];rev=[[] for _ in range(n)]
    for i,(u,v) in enumerate(A):out[u].append((v,i));rev[v].append((u,i))
    C=set()
    # Prefer short elementary exchanges, including parallel alternatives.
    pair={}
    for i,(u,v) in enumerate(A):pair.setdefault((u,v),[]).append(i)
    for (u,v),I in pair.items():
        if u==v:C.update((i,) for i in I)
        elif u<v and (v,u) in pair:C.update((i,j) for i in I for j in pair[v,u])
    for S in nx.strongly_connected_components(G):
        root=min(S)
        def paths(adj,back=False):
            P={root:()};Q=deque([root])
            while Q:
                u=Q.popleft()
                for v,i in adj[u]:
                    if v in S and v not in P:P[v]=(i,)+P[u] if back else P[u]+(i,);Q.append(v)
            return P
        P=paths(out);Q=paths(rev,True)
        for v in S:C.update(split_walk(A,root,P[v]+Q[v]))
        for i,(u,v) in enumerate(A):
            if u in S and v in S:C.update(split_walk(A,root,P[u]+(i,)+Q[v]))
    candidates=sorted(C,key=lambda c:(len(c),c));outer={};inner={};used=set();chosen=[];outer_cycles=[]
    for c in candidates:
        z=xor(g[i] for i in c)
        if binary_insert(outer,z,1<<len(outer_cycles)):outer_cycles.append(c)
        V={A[i][0] for i in c}
        if V.isdisjoint(used) and binary_insert(inner,z,1<<len(chosen)):
            used|=V;chosen.append(c)
    t=target^xor(labels[i] for i in M);a=binary_coordinates(inner,t)
    info={'outer_rank':len(outer),'inner_rank':len(inner),'saturated':len(inner)==len(outer),'outer_cycles':tuple(outer_cycles),'inner_cycles':tuple(chosen)}
    if a is not None:
        W=list(M)
        for j,c in enumerate(chosen):
            if a>>j&1:
                for i in c:W[A[i][0]]=i
        assert is_matching(n,E,W) and xor(labels[i] for i in W)==target
        return dict(info,status='SAT',witness=tuple(W))
    if binary_coordinates(outer,t) is None:return dict(info,status='UNSAT')
    return dict(info,status='OPEN')


def reduce_3dm(n,edges):
    n,E=validate(n,edges);R=color_core(n,E)
    if R['status']!='OPEN':return R
    ids=R['active'];F=[E[i] for i in ids];M=optimum(n,F,[0]*len(F));L=integer_exchange(n,F,M)
    T=lattice_test(L['basis'],tuple(1-a for a in L['base']));R['lattice']=T;R['lattice_rank']=L['basis'].cols
    if not T['member']:return dict(R,status='UNSAT',reason='integral exchange lattice')
    cols={c:i for i,c in enumerate(R['remaining'])};labels=[1<<cols[z] if z in cols else 0 for _,_,z in F];target=(1<<len(cols))-1
    A=affine_exchange(n,F,M,labels,target);R['affine']=A
    if A['status']=='SAT':
        W=tuple(ids[i] for i in A['witness']);assert counts(n,E,W)==(1,)*n
        return dict(R,status='SAT',witness=W)
    if A['status']=='UNSAT':return dict(R,status='UNSAT',reason='binary exchange hull')
    return R


def moment_masks(r,d):
    if not 0<=d<=r:raise ValueError('moment degree')
    return tuple(sum(1<<i for i in S) for j in range(d+1) for S in combinations(range(r),j))


def feature(x,masks):
    return sum((int(x&S==S))<<i for i,S in enumerate(masks))


def feature_basis(rows,masks):
    """Rows are (actual label, actual witness); retain only actual generators."""
    piv={};B=[]
    for x,w in rows:
        if binary_insert(piv,feature(x,masks),1<<len(B)):B.append((x,w))
    return B,piv


def moment_result(B,piv,masks,t):
    v=feature(t,masks);c=binary_coordinates(piv,v)
    R={'rank':len(B),'features':len(masks),'basis':tuple(B)}
    if c is None:
        def red(x):
            for k,(u,_) in sorted(piv.items(),reverse=True):
                if x>>k&1:x^=u
            return x
        j=(red(v)&-red(v)).bit_length()-1
        f=sum(((red(1<<i)>>j)&1)<<i for i in range(len(masks)))
        assert (f&v).bit_count()%2 and all(not (f&feature(x,masks)).bit_count()%2 for x,_ in B)
        return dict(R,status='UNSAT',separator=tuple(S for i,S in enumerate(masks) if f>>i&1))
    for x,w in B:
        if x==t:return dict(R,status='SAT',witness=w)
    return dict(R,status='OPEN',combination=tuple(i for i in range(len(B)) if c>>i&1))


def moment_product(tables,r,d,target,cap=None):
    """Exact degree-d feature span of a shared XOR-sum of independent tables.
    Feature(x+y)=feature(x)*feature(y) in truncated square-zero algebra.
    This is why only actual basis labels, not every partial label, survive.
    A span membership is not an attained target unless an actual row says so.
    """
    masks=moment_masks(r,d);B=[(0,())];piv={};stages=[];tests=0
    for T in tables:
        T=list(T)
        if any(not 0<=x<1<<r for x,_ in T):raise ValueError('label range')
        tests+=len(B)*len(T)
        B,piv=feature_basis(((a^b,w+(z,)) for a,w in B for b,z in T),masks)
        stages.append(len(B))
        if cap is not None and len(B)>cap:return {'status':'UNRESOLVED'}
    B,piv=feature_basis(B,masks)
    return dict(moment_result(B,piv,masks,target),stages=tuple(stages),tests=tests)


def path_moments(n,edges,s,t,r,d,target):
    """Exact feature span of actual directed acyclic s-to-t labelled paths.
    Each edge is (u,v,label). This evaluates a source DAG, not its path set.
    """
    E=tuple(edges);G=nx.DiGraph();G.add_nodes_from(range(n));out=[[] for _ in range(n)]
    for i,(u,v,x) in enumerate(E):
        if not (0<=u<n and 0<=v<n and 0<=x<1<<r):raise ValueError('path carrier')
        out[u].append((v,x,i));G.add_edge(u,v)
    if not 0<=s<n or not 0<=t<n or not nx.is_directed_acyclic_graph(G):raise ValueError('DAG required')
    masks=moment_masks(r,d);B=[[] for _ in range(n)];P=[{} for _ in range(n)];B[s],P[s]=feature_basis([(0,())],masks);tests=0;peak=1
    for u in nx.topological_sort(G):
        for v,x,i in out[u]:
            tests+=len(B[u])
            for a,w in B[u]:
                y=a^x
                if binary_insert(P[v],feature(y,masks),1<<len(B[v])):B[v].append((y,w+(i,)))
            peak=max(peak,len(B[v]))
    return dict(moment_result(B[t],P[t],masks,target),tests=tests,peak=peak)


