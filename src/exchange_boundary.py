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


def quadratic_path(h):
    """A layered DAG whose s-t path labels are exactly q(x)=1, where
    q=sum_i x_(2i)*x_(2i+1) over F2. Size O(h); no support enumeration.
    """
    ids={(0,0,0):0};E=[]
    def v(t):
        if t not in ids:ids[t]=len(ids)
        return ids[t]
    for j in range(h):
        for q in (0,1):
            u=(2*j,q,0)
            if u not in ids:continue
            for a in (0,1):
                i=v((2*j+1,q,a));E.append((v(u),i,a<<(2*j)))
                for b in (0,1):
                    k=v((2*j+2,q^(a&b),0));E.append((i,k,b<<(2*j+1)))
    t=ids[(2*h,1,0)]
    return len(ids),tuple(E),0,t


def binary_reduce(piv,x):
    c=0
    for k,(v,a) in sorted(piv.items(),reverse=True):
        if x>>k&1:x^=v;c^=a
    return x,c


def local_label_table(n,E,M,labels,node_cap):
    """Exact component support, with one actual matching per label; cap on
    search nodes, not on distinct labels. Counts intentionally not protected.
    """
    adj=[[] for _ in range(n)]
    for i,(u,v,_) in enumerate(E):adj[u].append(i)
    order=sorted(range(n),key=lambda u:len(adj[u]));base=xor(labels[i] for i in M);T={};nodes=0;w=[None]*n
    def visit(j,used,z):
        nonlocal nodes
        nodes+=1
        if node_cap is not None and nodes>node_cap:raise RuntimeError('local matching budget exhausted')
        if j==n:T.setdefault(z^base,tuple(w));return
        u=order[j]
        for i in adj[u]:
            v=E[i][1]
            if not used>>v&1:w[u]=i;visit(j+1,used|(1<<v),z^labels[i])
    visit(0,0,0)
    return list(T.items()),nodes


def component_decision(n,E,M,labels,target,degree=2,local_cap=10000,join_cap=4096):
    """Exact decision-specific SCC contraction. Saturated affine components
    are quotiented by actual disjoint exchanges. Other local supports are
    acquired under a search budget. A low-degree moment separator can
    reject without reconstructing their global support. Final exact
    target-window DP is optional and counts are not retained as authority.
    """
    A=arcs(n,E,M);G=nx.DiGraph();G.add_nodes_from(range(n));G.add_edges_from(A);H={};cycles=[];T=[];nodes=0;components=0;saturated=0
    base=xor(labels[i] for i in M)
    for C in nx.strongly_connected_components(G):
        components+=1;V=sorted(C);pos={u:j for j,u in enumerate(V)};right={E[M[u]][1]:j for j,u in enumerate(V)}
        I=[i for i,(u,v) in enumerate(A) if u in C and v in C];ids={i:j for j,i in enumerate(I)}
        F=[(pos[E[i][0]],right[E[i][1]],E[i][2]) for i in I];N=tuple(ids[M[u]] for u in V);L=[labels[i] for i in I];a=xor(L[j] for j in N)
        R=affine_exchange(len(V),F,N,L,a)
        if R['saturated']:
            saturated+=1
            for cyc in R['inner_cycles']:
                z=xor(L[j]^L[N[F[j][0]]] for j in cyc)
                if binary_insert(H,z,1<<len(cycles)):cycles.append(tuple(I[j] for j in cyc))
        else:
            try:Q,num=local_label_table(len(V),F,N,L,local_cap)
            except RuntimeError:return {'status':'UNRESOLVED','reason':'local matching cap','components':components}
            nodes+=num;T.append([(z,tuple(I[j] for j in w)) for z,w in Q])
    # Exact quotient by the attained independent translations from components.
    t=binary_reduce(H,target^base)[0];Q=[[(binary_reduce(H,z)[0],w) for z,w in L] for L in T];B={};raw=[]
    for L in Q:
        for z,_ in L:
            if binary_insert(B,z,1<<len(raw)):raw.append(z)
    u=binary_coordinates(B,t)
    info={'components':components,'saturated_components':saturated,'affine_rank':len(H),'residual_rank':len(B),'local_supports':tuple(len(L) for L in Q),'local_nodes':nodes}
    if u is None:return dict(info,status='UNSAT',reason='quotient affine hull')
    U=[[(binary_coordinates(B,z),w) for z,w in L] for L in Q];r=len(B)
    J=moment_product(U,r,min(degree,r),u);info['moment_rank']=J['rank'];info['moment_features']=J['features']
    if J['status']=='UNSAT':return dict(info,status='UNSAT',reason='moment separator',separator=J['separator'])
    if J['status']=='OPEN':
        if join_cap is None:return dict(info,status='UNRESOLVED',reason='moment hull only')
        from capacity_boundary import syndrome_glue
        J=syndrome_glue(U,u,cap=join_cap)
        if J['status']!='SAT':return dict(info,status=J['status'],reason='exact residual window' if J['status']=='UNSAT' else 'residual window cap')
    W=list(M)
    for w in J['witness']:
        for i in w:W[E[i][0]]=i
    delta=target^xor(labels[i] for i in W);b=binary_coordinates(H,delta);assert b is not None
    for j,cyc in enumerate(cycles):
        if b>>j&1:
            for i in cyc:W[E[i][0]]=i
    assert is_matching(n,E,W) and xor(labels[i] for i in W)==target
    return dict(info,status='SAT',witness=tuple(W))


def solve_3dm_frontier(n,edges,degree=2,local_cap=10000,join_cap=4096):
    n,E=validate(n,edges);R=reduce_3dm(n,E)
    if R['status']!='OPEN':return R
    ids=R['active'];F=[E[i] for i in ids];M=optimum(n,F,[0]*len(F));cols={c:i for i,c in enumerate(R['remaining'])};L=[1<<cols[z] if z in cols else 0 for _,_,z in F]
    J=component_decision(n,F,M,L,(1<<len(cols))-1,degree,local_cap,join_cap)
    R['component']=J;R['status']=J['status']
    if J['status']=='SAT':
        W=tuple(ids[i] for i in J['witness']);assert counts(n,E,W)==(1,)*n;R['witness']=W
    return R


def forced_hall(n,E,e):
    """Hall obstruction after forcing triple e and excluding its used color.
    Return None if the remaining ordinary bipartite graph has a perfect
    matching; otherwise actual deficient left set in original coordinates.
    """
    u,v,z=E[e];left=set(range(n))-{u};right=set(range(n))-{v};G=nx.Graph();G.add_nodes_from(left);G.add_nodes_from(n+j for j in right)
    G.add_edges_from((a,n+b) for a,b,c in E if a!=u and b!=v and c!=z)
    M=nx.algorithms.bipartite.maximum_matching(G,top_nodes=left)
    if all(a in M for a in left):return None
    S={a for a in left if a not in M};T=set();Q=deque(S)
    while Q:
        a=Q.popleft()
        for b in G[a]:
            if b in T:continue
            T.add(b)
            assert b in M
            j=M[b]
            if j not in S:S.add(j);Q.append(j)
    assert len(T)<len(S)
    return tuple(sorted(S))


def verify_forced_hall(n,E,e,S):
    u,v,z=E[e];S=set(S)
    if not S<=set(range(n))-{u}:return False
    N={b for a,b,c in E if a in S and b!=v and c!=z}
    return len(N)<len(S)


def conditional_hall(n,edges):
    """Iterate source-relative, single-triple Hall exclusions. Each deletion
    has a local checkable Hall receipt; no branching on unproved choices.
    """
    n,E=validate(n,edges);active=list(range(len(E)));trace=[];calls=0
    while True:
        F=[E[i] for i in active];M=optimum(n,F,[0]*len(F));calls+=1
        if M is None:return {'status':'UNSAT','active':tuple(active),'trace':trace,'calls':calls}
        if counts(n,F,M)==(1,)*n:return {'status':'SAT','witness':tuple(active[i] for i in M),'active':tuple(active),'trace':trace,'calls':calls}
        drop={}
        for j in range(len(F)):
            S=forced_hall(n,F,j);calls+=1
            if S is not None:
                assert verify_forced_hall(n,F,j,S);drop[j]=S
        if not drop:return {'status':'OPEN','active':tuple(active),'trace':trace,'calls':calls}
        trace.append({'active':tuple(active),'deletions':tuple((active[j],S) for j,S in drop.items())})
        active=[i for j,i in enumerate(active) if j not in drop]


def nonempty_exchange_family(h):
    """3DM with every proper relative parity projection passing, yet no
    rainbow. Root's compulsory cycle visits a nonempty subset of pairs.
    """
    if h<2:raise ValueError('h>=2')
    r=2*h;n=r+1;E=[(u,u,u) for u in range(r)]
    E.extend((r,u,r) for u in range(r))
    for u in range(r):
        E.append((u,r,u^1))
        E.extend((u,v,u^1) for v in range(2*(u//2+1),r))
    return n,E


def poly_rem(a,b):
    while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a


def poly_gcd(a,b):
    while b:a,b=b,poly_rem(a,b)
    return a


class BinaryField:
    """Small exact binary extension. Search irreducibles deterministically.
    Construction cost is polynomial in field order, which is explicitly
    chosen polynomial in the acquisition/error budget in the theorem.
    """
    def __init__(self,b=8):
        if b<1:raise ValueError('field degree')
        self.b=b;self.q=1<<b
        for a in range(self.q+1,2*self.q,2):
            x=poly_rem(2,a);z=x;ok=True
            for i in range(1,b+1):
                z=self._mul(z,z,a)
                if i<=b//2 and poly_gcd(z^x,a)!=1:ok=False;break
            if ok and z==x:self.f=a;break
        else:raise AssertionError('no irreducible found')
    def _mul(self,a,b,f):
        z=0
        while b:
            if b&1:z^=a
            b>>=1;a<<=1
            if a&self.q:a^=f
        return z
    def mul(self,a,b):return self._mul(a,b,self.f)
    def inv(self,a):
        if not a:raise ZeroDivisionError
        x=a;z=1;k=self.q-2
        while k:
            if k&1:z=self.mul(z,x)
            x=self.mul(x,x);k>>=1
        return z


class MomentRing:
    """F_{2^b}[eta]/(eta_i^2, monomials of degree>d), sparse coefficients."""
    def __init__(self,r,d,F):self.r=r;self.d=d;self.F=F;self.masks=moment_masks(r,d);self.cache={}
    def phi(self,s):
        if s not in self.cache:self.cache[s]={a:1 for a in self.masks if s&a==a}
        return self.cache[s]
    def add(self,a,b):
        c=dict(a)
        for i,x in b.items():
            y=c.get(i,0)^x
            if y:c[i]=y
            else:c.pop(i,None)
        return c
    def scale(self,a,b):return {i:self.F.mul(x,b) for i,x in a.items()} if b else {}
    def mul(self,a,b):
        c={};F=self.F
        for i,x in a.items():
            for j,y in b.items():
                if i&j or (i|j).bit_count()>self.d:continue
                k=i|j;z=c.get(k,0)^F.mul(x,y)
                if z:c[k]=z
                else:c.pop(k,None)
        return c
    def inv(self,a):
        c=self.F.inv(a.get(0,0));u=self.scale({i:x for i,x in a.items() if i},c);z={0:1};s=z
        for _ in range(self.d):
            z=self.mul(z,u)
            if not z:break
            s=self.add(s,z)
        return self.scale(s,c)


def det_units(A,R):
    A=[[dict(a) for a in row] for row in A];n=len(A);z={0:1}
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i].get(0,0)),None)
        if j is None:return None
        A[i],A[j]=A[j],A[i];a=A[i][i];z=R.mul(z,a);b=R.inv(a)
        for j in range(i+1,n):
            if A[j][i]:
                c=R.mul(A[j][i],b)
                for k in range(i+1,n):A[j][k]=R.add(A[j][k],R.mul(c,A[i][k]))
    return z


def det_moments(A,R):
    """Exact numerical determinant over the local ring even if the base
    matrix is singular. Interpolate det(A+xI) from unit-pivot shifts.
    """
    z=det_units(A,R)
    if z is not None:return z
    n=len(A);F=R.F
    if F.q<=2*n+1:raise ValueError('larger field needed for singular interpolation')
    T=[]
    for a in range(1,F.q):
        B=[[R.add(A[i][j],{0:a}) if i==j else A[i][j] for j in range(n)] for i in range(n)];z=det_units(B,R)
        if z is not None:T.append((a,z))
        if len(T)==n+1:break
    assert len(T)==n+1
    z={}
    for a,v in T:
        c=1
        for b,_ in T:
            if a!=b:c=F.mul(c,F.mul(b,F.inv(a^b)))
        z=R.add(z,R.scale(v,c))
    return z


def matching_moments(n,E,labels,weights,R,left=None,right=None):
    """Evaluate the formal same-word matching feature polynomial on a
    specified weight assignment. Every edge has its own weight variable.
    """
    left=tuple(range(n)) if left is None else tuple(left);right=tuple(range(n)) if right is None else tuple(right)
    if len(left)!=len(right) or len(E)!=len(labels) or len(E)!=len(weights):raise ValueError('matrix carrier')
    L={u:i for i,u in enumerate(left)};V={v:i for i,v in enumerate(right)};A=[[{} for _ in right] for _ in left]
    for (u,v,_),s,z in zip(E,labels,weights):
        if u in L and v in V and z:
            i,j=L[u],V[v];A[i][j]=R.add(A[i][j],R.scale(R.phi(s),z))
    return det_moments(A,R)


def query_moment(n,E,labels,separator,R,rng,trials=3):
    """Find a real perfect matching on which the Boolean separator is one.
    Independent random weights; zero after all trials is NOT an exact NO.
    Cofactor expansion with the same weights lifts any nonzero result.
    """
    F=R.F;f=tuple(separator);evals=0
    def value(a,s=0):return xor(R.mul(a,R.phi(s)).get(i,0) for i in f)
    for _ in range(trials):
        W=[rng.randrange(F.q) for _ in E];Z=matching_moments(n,E,labels,W,R);evals+=1
        if value(Z):break
    else:return {'status':'PIT_ZERO','evaluations':evals}
    left=list(range(n));right=set(range(n));s=0;M=[]
    while left:
        u=left[0];found=False
        for j,(a,v,_) in enumerate(E):
            if a!=u or v not in right or not W[j]:continue
            B=matching_moments(n,E,labels,W,R,left[1:],sorted(right-{v}));evals+=1
            if value(B,s^labels[j]):
                M.append(j);s^=labels[j];left=left[1:];right.remove(v);found=True;break
        assert found
    assert is_matching(n,E,M) and sum(s&i==i for i in f)%2==1
    return {'status':'WITNESS','matching':tuple(M),'label':s,'evaluations':evals}


def acquire_target_moments(n,E,labels,r,d,target,rng,field_degree=16,trials=3):
    """Target-directed actual matching feature acquisition. Each nonzero
    query enlarges the span. PIT_ZERO is a probabilistic candidate for a
    global vanishing certificate, not admitted deterministic UNSAT.
    """
    F=BinaryField(field_degree);R=MomentRing(r,d,F);B=[];piv={};queries=evals=0
    while True:
        T=moment_result(B,piv,R.masks,target)
        if T['status']!='UNSAT':return dict(T,queries=queries,evaluations=evals,field_order=F.q)
        Q=query_moment(n,E,labels,T['separator'],R,rng,trials);queries+=1;evals+=Q['evaluations']
        if Q['status']=='PIT_ZERO':
            return dict(T,status='PIT_ZERO',queries=queries,evaluations=evals,field_order=F.q,per_query_error=min(1,n/F.q)**trials)
        a=Q['label'];assert binary_insert(piv,feature(a,R.masks),1<<len(B));B.append((a,Q['matching']))


def force_triple(n,E,e):
    """Delete the three consumed coordinates and translate the actual source.
    Returns the reduced triples and their original indices.
    """
    a,b,c=E[e];I=[i for i,(u,v,z) in enumerate(E) if u!=a and v!=b and z!=c]
    return [(E[i][0]-int(E[i][0]>a),E[i][1]-int(E[i][1]>b),E[i][2]-int(E[i][2]>c)) for i in I],tuple(I)


def conditioned_proof(n,edges,depth):
    """Bounded source conditioning with exact face/lattice/affine leaf tests.
    Depth controls actual triple choices, not a relaxation's degree. Failure
    to close the tree returns OPEN. The tree is an executable reference;
    serialized independent certificate replay remains separate.
    """
    n,E=validate(n,edges)
    if depth<0:raise ValueError('depth')
    R=reduce_3dm(n,E);nodes=1
    if R['status']!='OPEN' or not depth:return dict(R,nodes=nodes)
    I=R['active'];F=[E[i] for i in I];u=min(range(n),key=lambda a:sum(x==a for x,_,_ in F));children=[];unresolved=False
    for j,(a,b,c) in enumerate(F):
        if a!=u:continue
        T,J=force_triple(n,F,j);Q=conditioned_proof(n-1,T,depth-1);nodes+=Q['nodes'];children.append((I[j],Q))
        if Q['status']=='SAT':
            W=(I[j],)+tuple(I[J[i]] for i in Q['witness']);W=tuple(sorted(W,key=lambda i:E[i][0]));assert is_matching(n,E,W) and counts(n,E,W)==(1,)*n
            return dict(R,status='SAT',witness=W,nodes=nodes,children=children)
        unresolved|=Q['status']!='UNSAT'
    return dict(R,status='OPEN' if unresolved else 'UNSAT',nodes=nodes,children=children)
