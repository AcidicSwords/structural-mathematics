"""JP.15-19: exact capacity/degree-two boundaries and target syndrome gluing.
NetworkX is used only for the ordinary perfect-matching backend. A zero
randomized Pfaffian evaluation is unresolved, not an UNSAT certificate.
"""
from collections import deque, defaultdict
from itertools import combinations, product
from operator import index


def flow_boundary(n, edges, k, exterior):
    """Return an exact max allocation and Hall cut, with no clipped PB output.
    edges are loopless pairs of vertices, exterior[v] is the satisfied count.
    """
    n=index(n); E=tuple(tuple(map(index,e)) for e in edges)
    k=tuple(map(index,k)); exterior=tuple(map(index,exterior))
    if n<0 or len(k)!=n or len(exterior)!=n or any(a<0 for a in k+exterior):
        raise ValueError('demand carrier')
    if any(len(e)!=2 or e[0]==e[1] or not all(0<=v<n for v in e) for e in E):
        raise ValueError('edge carrier')
    d=[max(0,a-b) for a,b in zip(k,exterior)]
    owner=[None]*len(E); assigned=[set() for _ in range(n)]; F=0
    while True:
        # Alternating augmenting paths from unallocated edge resources.
        pe={i:None for i,v in enumerate(owner) if v is None};pv={}
        Q=deque(('e',i) for i in pe); end=None
        while Q and end is None:
            kind,j=Q.popleft()
            if kind=='e':
                for v in E[j]:
                    if owner[j]==v or v in pv:continue
                    pv[v]=j
                    if len(assigned[v])<d[v]:end=v;break
                    Q.append(('v',v))
            else:
                for i in assigned[j]:
                    if i not in pe:pe[i]=j;Q.append(('e',i))
        if end is None:
            S=tuple(v for v in range(n) if v not in pv and d[v]>0)
            ss=set(S);inc=sum(any(v in ss for v in e) for e in E)
            deficiency=sum(d[v] for v in S)-inc
            assert deficiency==sum(d)-F
            result={'allocation':tuple(owner),'deficiency':deficiency,'cut':S,
                    'rhs':sum(k[v] for v in S)-inc}
            if not deficiency:
                result.update(status='SAT',heads=tuple(e[0] if a is None else a for e,a in zip(E,owner)))
            else:result['status']='CUT'
            assert verify_flow(n,E,k,exterior,result)
            return result
        v=end
        while True:
            i=pv[v];old=owner[i];owner[i]=v;assigned[v].add(i)
            if old is None:break
            assigned[old].remove(i);assert pe[i]==old;v=old
        F+=1


def verify_flow(n,E,k,s,R):
    """Check primal allocation and a dual cut with identical gap."""
    d=[max(0,a-b) for a,b in zip(k,s)];a=R['allocation'];S=set(R['cut'])
    if len(a)!=len(E) or not S<=set(range(n)) or len(S)!=len(R['cut']):return False
    count=[0]*n
    for e,v in zip(E,a):
        if v is not None:
            if v not in e:return False
            count[v]+=1
    if any(x>y for x,y in zip(count,d)):return False
    inc=sum(any(v in S for v in e) for e in E)
    gap=sum(d)-sum(count)
    if gap!=R['deficiency'] or gap!=sum(d[v] for v in S)-inc:return False
    if R['rhs']!=sum(k[v] for v in S)-inc:return False
    if gap:
        return R['status']=='CUT' and sum(s[v] for v in S)<R['rhs']
    h=R.get('heads',());c=[0]*n
    if R['status']!='SAT' or len(h)!=len(E):return False
    for e,v in zip(E,h):
        if v not in e:return False
        c[v]+=1
    return all(x>=y for x,y in zip(c,d))


def constraint_ok(constraints, x):
    for lits,l,u,p in constraints:
        s=sum(x[abs(a)-1]==int(a>0) for a in lits)
        if not l<=s<=u or (p is not None and s%2!=p):return False
    return True


def compile_matching(n, constraints):
    """Exact signed degree-two interval/parity-interval reduction.
    Each bit may occur at most twice, counting literal positions. Return
    (graph, indicator edges and offsets), or None for an empty local domain.
    A bit equals membership of its indicator edge XOR its offset.
    """
    import networkx as nx
    n=index(n); C=[];occ=[[] for _ in range(n)]
    if n<0:raise ValueError('variable count')
    def append(lits,l,u,p):
        lits=tuple(map(index,lits));l=index(l);u=index(u)
        if any(not 1<=abs(a)<=n for a in lits) or p not in (None,0,1):raise ValueError('constraint')
        i=len(C);C.append((lits,l,u,p))
        for j,a in enumerate(lits):occ[abs(a)-1].append((i,j,a>0))
    for row in constraints:append(*row)
    if any(len(L)>2 for L in occ):raise ValueError('not a degree-two source')
    # Free singleton constraint(s) for unpaired and unused bits.
    for v,L in enumerate(occ):
        while len(L)<2:append((v+1,),0,1,None)
    parent=list(range(len(C)))
    def root(i):
        while parent[i]!=i:parent[i]=parent[parent[i]];i=parent[i]
        return i
    for (i,_,_),(j,_,_) in occ:parent[root(i)]=root(j)
    G=nx.Graph();terminal=[];pool=defaultdict(list);parts=defaultdict(list)
    def node(i):
        v=len(G);G.add_node(v);parts[root(i)].append(v);return v
    for i,(lits,l,u,p) in enumerate(C):
        d=len(lits);l=max(0,l);u=min(d,u)
        if p is not None:l+=(p-l)%2;u-=(u-p)%2
        if l>u:return None
        T=[node(i) for _ in lits];terminal.append(T)
        mandatory=[node(i) for _ in range(d-u)];optional=[node(i) for _ in range(u-l)]
        G.add_edges_from((a,b) for a in T for b in mandatory+optional)
        if p is None:pool[root(i)].extend(optional)
        else:G.add_edges_from(combinations(optional,2))
    indicators=[]
    for (i,j,a),(k,l,b) in occ:
        u=terminal[i][j];v=terminal[k][l]
        if a==b:G.add_edge(u,v);edge=(u,v)
        else:
            z=node(i);G.add_edge(u,z);G.add_edge(v,z);edge=(u,z)
        indicators.append((tuple(sorted(edge)),int(not a)))
    for i in list(parts):
        P=pool[i];G.add_edges_from(combinations(P,2))
        if len(parts[i])%2:
            z=node(i);G.add_edges_from((z,v) for v in P)
    return G,tuple(indicators)


def matching_witness(compiled):
    import networkx as nx
    if compiled is None:return None
    G,ind=compiled;M={tuple(sorted(e)) for e in nx.max_weight_matching(G,maxcardinality=True)}
    if 2*len(M)!=len(G):return None
    return tuple(int(e in M)^a for e,a in ind)


class Basis:
    """Binary row span and linear canonical quotient; bit-packed coordinates."""
    def __init__(self,vs=()):
        self.piv={}
        for v in vs:self.add(v)
    def reduce(self,v):
        for k,w in sorted(self.piv.items(),reverse=True):
            if v>>k&1:v^=w
        return v
    def add(self,v):
        v=self.reduce(v)
        if not v:return False
        self.piv[v.bit_length()-1]=v;return True
    def contains(self,v):return self.reduce(v)==0
    def __len__(self):return len(self.piv)
    def join(self,other):return Basis([*self.piv.values(),*other.piv.values()])


def balanced_tree(leaves):
    if len(leaves)==1:return leaves[0]
    j=len(leaves)//2;return (balanced_tree(leaves[:j]),balanced_tree(leaves[j:]))


def syndrome_glue(tables,target=0,tree=None,cap=None):
    """Tables of (binary syndrome, actual payload); repeated labels count.
    Exact target-only DP, retaining only the affine compatibility window.
    cap limits retained entries at a node; refusal is UNRESOLVED.
    """
    tables=[list(T) for T in tables];target=index(target)
    if target<0 or any(index(v)<0 for T in tables for v,_ in T):raise ValueError('syndrome')
    n=len(tables)
    if any(not T for T in tables):return {'status':'UNSAT','count':0}
    if not n:return {'status':'SAT' if not target else 'UNSAT','count':int(not target),'witness':()}
    tau=target;shift=[];local=[]
    for T in tables:
        b=index(T[0][0]);tau^=b;shift.append(b);local.append(Basis(index(v)^b for v,_ in T))
    tree=balanced_tree(list(range(n))) if tree is None else tree
    spans={};seen=[]
    def prepare(t):
        if isinstance(t,int):
            if not 0<=t<n:raise ValueError('tree leaf')
            seen.append(t);L=local[t]
        else:
            if not isinstance(t,tuple) or len(t)!=2:raise ValueError('binary tree')
            L=prepare(t[0]).join(prepare(t[1]))
        spans[t]=L;return L
    total=prepare(tree)
    if sorted(seen)!=list(range(n)):raise ValueError('each leaf exactly once')
    if not total.contains(tau):return {'status':'UNSAT','count':0,'affine_rejection':True}
    widths={};retained=peak=pairs=0;messages={}
    class Limit(Exception):pass
    def visit(t,outside):
        nonlocal retained,peak,pairs
        L=spans[t];w=len(L)+len(outside)-len(L.join(outside));widths[t]=w
        Q={}
        def put(v,c,back):
            if v in Q:Q[v]=(Q[v][0]+c,Q[v][1])
            else:
                Q[v]=(c,back)
                if cap is not None and len(Q)>cap:raise Limit
        if isinstance(t,int):
            for v,payload in tables[t]:
                v=index(v)^shift[t]
                if outside.contains(v^tau):put(v,1,payload)
        else:
            a,b=t;A=visit(a,outside.join(spans[b]));B=visit(b,outside.join(spans[a]))
            buckets=defaultdict(list)
            for y in B:buckets[outside.reduce(y)].append(y)
            for x,(cx,_) in A.items():
                for y in buckets[outside.reduce(x^tau)]:
                    pairs+=1;put(x^y,cx*B[y][0],(x,y))
        assert len(Q)<=1<<w
        messages[t]=Q;retained+=len(Q);peak=max(peak,len(Q));return Q
    try:R=visit(tree,Basis())
    except Limit:return {'status':'UNRESOLVED'}
    stats={'width':max(widths.values()),'peak_entries':peak,'retained_entries':retained,'join_pairs':pairs,'syndrome_rank':len(total)}
    if tau not in R:return dict(stats,status='UNSAT',count=0)
    payload=[None]*n
    def recover(t,v):
        back=messages[t][v][1]
        if isinstance(t,int):payload[t]=back
        else:recover(t[0],back[0]);recover(t[1],back[1])
    recover(tree,tau)
    return dict(stats,status='SAT',count=R[tau][0],witness=tuple(payload))


def occurrence_labels(n,clauses):
    """Label every occurrence by the copy-consistency path equations."""
    n=index(n)
    if n<0:raise ValueError('variable count')
    C=[tuple(map(index,c)) for c in clauses];occ=[[] for _ in range(n)]
    for i,c in enumerate(C):
        for j,a in enumerate(c):
            if not 1<=abs(a)<=n:raise ValueError('literal')
            occ[abs(a)-1].append((i,j))
    labels=[[0]*len(c) for c in C];r=0
    for L in occ:
        for (i,j),(k,l) in zip(L,L[1:]):labels[i][j]^=1<<r;labels[k][l]^=1<<r;r+=1
    return C,tuple(map(tuple,labels)),occ,r


def clause_syndromes(n,clauses):
    """Clone occurrences, synchronize by a path of equality equations.
    Return local 0/1 truth tables as seven-point syndrome sets for 3-clauses
    with distinct, repeated variables. Local payloads are clone assignments.
    Zero syndrome means all copies agree. Enumeration is local to each clause.
    """
    C,labels,occ,r=occurrence_labels(n,clauses)
    tables=[]
    for c,U in zip(C,labels):
        T=[]
        for x in product((0,1),repeat=len(c)):
            if not any(b==int(a>0) for a,b in zip(c,x)):continue
            s=0
            for b,v in zip(x,U):
                if b:s^=v
            T.append((s,x))
        tables.append(T)
    return tables,labels,occ,r


def solve_clause_syndromes(n,clauses,tree=None,cap=None):
    C=list(map(tuple,clauses));T,_,occ,r=clause_syndromes(n,C)
    R=syndrome_glue(T,0,tree,cap)
    if R['status']=='SAT':
        x=[]
        for L in occ:
            a={R['witness'][i][j] for i,j in L};assert len(a)<=1;x.append(next(iter(a),0))
        assert all(any(x[abs(a)-1]==int(a>0) for a in c) for c in C)
        R['witness']=tuple(x);R['count']*=1<<sum(not L for L in occ)
    return R


class TaggedBasis:
    """Span with actual generator coefficients for witness reconstruction."""
    def __init__(self,vs):
        self.piv={}
        for j,v in enumerate(vs):
            v,c=self.reduce(v,1<<j)
            if v:self.piv[v.bit_length()-1]=(v,c)
    def reduce(self,v,c=0):
        for k,(w,a) in sorted(self.piv.items(),reverse=True):
            if v>>k&1:v^=w;c^=a
        return v,c
    def coordinates(self,v):
        v,c=self.reduce(v)
        return None if v else c


def xor_all(vs):
    z=0
    for v in vs:z^=v
    return z


def affine_syndrome_glue(tables, blocks, target=0, tree=None, cap=None):
    """Each symbolic block (base, generators) supplies one actual choice per
    binary generator-parameter vector. Parameters need not be syndrome-injective.
    This contract gives exact counts, including the kernel multiplicity.
    """
    T=[list(L) for L in tables];B=[(index(b),tuple(map(index,g))) for b,g in blocks]
    if target<0 or any(b<0 or any(v<0 for v in g) for b,g in B) or any(v<0 for L in T for v,_ in L):
        raise ValueError('negative syndrome')
    generators=[v for _,g in B for v in g];base=xor_all(b for b,_ in B)
    C=TaggedBasis(generators)
    Q=[[(C.reduce(v)[0],(v,p)) for v,p in L] for L in T]
    R=syndrome_glue(Q,C.reduce(target^base)[0],tree,cap)
    R['eliminated_affine_rank']=len(C.piv)
    if R['status']=='SAT':
        delta=target^base^xor_all(v for v,_ in R['witness']);a=C.coordinates(delta)
        assert a is not None
        j=0;choice=[]
        for _,g in B:
            choice.append(tuple((a>>(j+i))&1 for i in range(len(g))));j+=len(g)
        assert xor_all([base,*[v for (_,g),bits in zip(B,choice) for v,b in zip(g,bits) if b],*[v for v,_ in R['witness']]])==target
        R['witness']=tuple(p for _,p in R['witness']);R['affine_choices']=tuple(choice)
        R['count']*=1<<(len(generators)-len(C.piv))
    return R


def pfaffian_mod(A,p):
    """Exact skew elimination over an odd prime field. Matrix supplied square."""
    A=[list(row) for row in A];n=len(A)
    if n%2:return 0
    result=1
    for k in range(0,n,2):
        j=next((j for j in range(k+1,n) if A[k][j]%p),None)
        if j is None:return 0
        if j!=k+1:
            A[j],A[k+1]=A[k+1],A[j]
            for row in A:row[j],row[k+1]=row[k+1],row[j]
            result=-result
        a=A[k][k+1]%p;result=result*a%p;inv=pow(a,-1,p)
        for i in range(k+2,n):
            for j in range(i+1,n):
                b=(A[i][j]-(A[k][i]*A[k+1][j]-A[k][j]*A[k+1][i])*inv)%p
                A[i][j]=b;A[j][i]=-b%p
    return result%p


def gauge_labels(n,E,labels,target):
    """Vertex gauge: edge labels l(u,v) -> l(u,v)+h(u)+h(v).
    Each perfect matching shifts by exactly the sum of vertex potentials.
    Clear a spanning forest, then compress its remaining cycle labels.
    """
    adj=[[] for _ in range(n)];h=[None]*n
    for j,(u,v) in enumerate(E):adj[u].append((v,j));adj[v].append((u,j))
    for r in range(n):
        if h[r] is not None:continue
        h[r]=0;Q=deque([r])
        while Q:
            u=Q.popleft()
            for v,j in adj[u]:
                if h[v] is None:h[v]=h[u]^labels[j];Q.append(v)
    L=[l^h[u]^h[v] for l,(u,v) in zip(labels,E)];t=target^xor_all(h)
    # Coordinates in an actual independent sublist, not ambient label width.
    B=Basis();G=[]
    for v in L:
        if B.add(v):G.append(v)
    C=TaggedBasis(G)
    return tuple(C.coordinates(v) for v in L),C.coordinates(t),len(G)


def target_pfaffian(n,edges,labels,target,weights,p,cap=None):
    """Evaluate target-labelled Pfaffian coefficient after vertex-gauge
    compression. None means exact label-span rejection; 0 need not mean
    no matching. Cap raises rather than misclassifying. Simple graph input.
    """
    from math import isqrt
    n=index(n);E=tuple(tuple(sorted(map(index,e))) for e in edges);L=tuple(map(index,labels));W=tuple(map(index,weights));t=index(target)
    if p<3 or any(p%a==0 for a in range(2,isqrt(p)+1)):raise ValueError('odd prime required')
    if n<0 or len(set(E))!=len(E) or any(len(e)!=2 or not 0<=e[0]<e[1]<n for e in E) or len(E)!=len(L) or len(E)!=len(W) or t<0 or any(v<0 for v in L):raise ValueError('matching carrier')
    if n%2:return None,0
    S,u,r=gauge_labels(n,E,L,t)
    if u is None:return None,r
    if cap is not None and (1<<r)>cap:raise RuntimeError('character budget exhausted')
    z=0
    for q in range(1<<r):
        A=[[0]*n for _ in range(n)]
        for (i,j),v,w in zip(E,S,W):
            a=(-w if (q&v).bit_count()%2 else w)%p;A[i][j]=a;A[j][i]=-a%p
        a=pfaffian_mod(A,p);z+=-a if (q&u).bit_count()%2 else a
    return z*pow(pow(2,r,p),-1,p)%p,r


def labelled_matching_witness(n,edges,labels,target,weights,p,cap=None):
    """A nonzero evaluation has a deterministic actual-matching lift by
    Pfaffian expansion, using the SAME weights on every minor. Zero returns
    unresolved. Only gauge exclusion/odd order is an exact rejection here.
    """
    E=tuple(tuple(sorted(e)) for e in edges);L=tuple(labels);W=tuple(weights)
    z,r=target_pfaffian(n,E,L,target,W,p,cap)
    if z is None:return {'status':'UNSAT','gauge_rank':r}
    if not z:return {'status':'UNRESOLVED','gauge_rank':r}
    vertices=list(range(n));ids=list(range(len(E)));t=target;out=[]
    while vertices:
        a=vertices[0];found=False
        for i in ids:
            if a not in E[i] or W[i]%p==0:continue
            b=next(v for v in E[i] if v!=a);V=[v for v in vertices if v not in (a,b)];pos={v:j for j,v in enumerate(V)}
            J=[j for j in ids if all(v in pos for v in E[j])]
            q,_=target_pfaffian(len(V),[tuple(pos[v] for v in E[j]) for j in J],[L[j] for j in J],t^L[i],[W[j] for j in J],p,cap)
            if q:
                out.append(i);vertices,ids,t=V,J,t^L[i];found=True;break
        assert found
    assert t==0 and len(out)*2==n
    return {'status':'SAT','edges':tuple(out),'gauge_rank':r}


def polarity_free(n,clauses):
    """Use one fixed nonzero-block product for all signs on these scopes."""
    C=list(map(tuple,clauses));T,L,occ,r=clause_syndromes(n,[tuple(map(abs,c)) for c in C])
    target=xor_all(v for c,U in zip(C,L) for a,v in zip(c,U) if a<0)
    return T,L,occ,r,target


def universal_cnf(n,active):
    """Fixed topology for all exactly-three-distinct-variable CNFs on n bits.
    Each possible signed clause has an activation flag; flag signs alone
    depend on the input. Count lifts have constant multiplicity 2^(4M).
    Return total variables, fixed-topology signed clauses, supplied tree,
    and the multiplicity exponent. Repeated source clauses are immaterial.
    """
    if n<3:raise ValueError('n >= 3 required')
    active={tuple(sorted(c,key=abs)) for c in active};C=[];trees=[];nextv=n
    all_clauses=[tuple(a if b else -a for a,b in zip(I,s)) for I in combinations(range(1,n+1),3) for s in product((0,1),repeat=3)]
    if not active<=set(all_clauses):raise ValueError('exact three distinct variables')
    for clause in all_clauses:
        l1,l2,l3=clause;a,z,p,q,b,c=range(nextv+1,nextv+7);nextv+=6
        j=len(C)
        # z iff (l1 OR l2), with two free padding bits p,q.
        C.extend([(-l1,z,p),(-l1,z,-p),(-l2,z,q),(-l2,z,-q),(l1,l2,-z),(-a,z,l3)])
        L=a if clause in active else -a
        C.extend((L,b*s,c*t) for s,t in product((-1,1),repeat=2))
        trees.append(balanced_tree(list(range(j,len(C)))))
    return nextv,C,balanced_tree(trees),4*len(all_clauses)


def labelled_clause_compiler(n,clauses):
    """Reduce arbitrary explicit CNF to one matching with a parity target.
    A distinct private bit is used per literal occurrence; their copy
    constraints become labels on indicator edges. Width-three clauses
    yield a disjoint union of bounded-size matching gadgets.
    """
    C,U,occ,r=occurrence_labels(n,clauses)
    rows=[];labels=[];j=0
    for c,L in zip(C,U):
        lits=[]
        for a,v in zip(c,L):j+=1;lits.append(j if a>0 else -j);labels.append(v)
        rows.append((tuple(lits),1,len(lits),None))
    compiled=compile_matching(j,rows)
    if compiled is None:return None
    G,ind=compiled;E=tuple(sorted(tuple(sorted(e)) for e in G.edges));edge_labels={e:0 for e in E};target=0
    for (e,a),v in zip(ind,labels):edge_labels[e]^=v;target^=v if a else 0
    return G,ind,E,tuple(edge_labels[e] for e in E),target,r


def affine_window(inside, outside, inner, target):
    """Inside/outside are certified outer affine charts (base, directions).
    inner is an attained affine chart inside the first. If the entire
    compatible window is in inner, return COVERED; no nonmembership claim
    follows from UNRESOLVED. This is decision-only, not multiplicity.
    """
    a,U=inside;b,V=outside;c,W=inner
    U=tuple(Basis(U).piv.values());V=tuple(Basis(V).piv.values());Z=Basis(W);A=Basis(U)
    if not A.contains(c^a) or not all(A.contains(v) for v in Z.piv.values()):raise ValueError('inner not contained in outer')
    M=TaggedBasis(U+V);q=M.coordinates(target^a^b)
    if q is None:return {'status':'EMPTY'}
    w=a^xor_all(v for i,v in enumerate(U) if q>>i&1)
    if not Z.contains(w^c):return {'status':'UNRESOLVED','outside_inner':w}
    # Kernel relations of U+V; their U parts generate U intersect V.
    C=TaggedBasis([]);I=Basis()
    for j,v in enumerate(U+V):
        x,y=C.reduce(v,1<<j)
        if x:C.piv[x.bit_length()-1]=(x,y)
        else:I.add(xor_all(u for i,u in enumerate(U) if y>>i&1))
    for v in I.piv.values():
        if not Z.contains(v):return {'status':'UNRESOLVED','outside_inner':w^v}
    return {'status':'COVERED','representative':w,'directions':tuple(I.piv.values())}


def canonical_span(vs):
    """Unique reduced binary row basis for a subspace key."""
    B=Basis(vs);rows=[]
    for k,v in sorted(B.piv.items()):
        for w in rows:
            if (v>>(w.bit_length()-1))&1:v^=w
        rows.append(v)
    return tuple(rows)


def span_target(spaces,target=0,modulus=None,cap=None):
    """Target coefficient of product of (1_U - delta_0) in F2-group algebra.
    Merge identical subspaces, weighted by exact overlap multiplicity;
    prune unreachable target and zero coefficients. Modular zero is not
    an UNSAT certificate unless an external count bound supplies lifting.
    """
    raw=[tuple(map(index,L)) for L in spaces];t=index(target)
    if t<0 or any(v<0 for L in raw for v in L):raise ValueError('negative syndrome')
    U=[canonical_span(L) for L in raw]
    if modulus is not None and modulus<2:raise ValueError('modulus')
    suffix=[()]*(len(U)+1)
    for j in range(len(U)-1,-1,-1):suffix[j]=canonical_span(U[j]+suffix[j+1])
    if not Basis(suffix[0]).contains(t):return {'status':'EXACT','coefficient':0,'peak':0,'transfers':0}
    D={():1};peak=1;steps=0
    if cap is not None and cap<1:return {'status':'UNRESOLVED'}
    for j,L in enumerate(U):
        N={}
        def put(V,a):
            if not a or not Basis(V+suffix[j+1]).contains(t):return
            a+=N.get(V,0)
            if modulus is not None:a%=modulus
            if a:N[V]=a
            else:N.pop(V,None)
        for V,c in D.items():
            W=canonical_span(V+L);overlap=len(V)+len(L)-len(W)
            put(V,-c);put(W,c<<overlap);steps+=2
            if cap is not None and len(N)>cap:return {'status':'UNRESOLVED'}
        D=N;peak=max(peak,len(D))
    z=sum(D.values());return {'status':'EXACT','coefficient':z if modulus is None else z%modulus,'peak':peak,'transfers':steps}
