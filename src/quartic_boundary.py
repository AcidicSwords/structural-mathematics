"""Exact quartic/paired-matching boundary charts over a prime field.

Vertex order: an even exterior prefix, then ordered blocks of four. A block
may be covered by its two designated pair edges (weight product w), or by
unpaired edges. A numerical zero is NOT a symbolic identity certificate.
"""
from itertools import combinations
from operator import index
from math import isqrt


def checked(A, exterior, weights, p):
    p=index(p); d=index(exterior); w=tuple(index(x)%p for x in weights) if p>=2 else ()
    if p<2 or any(p%a==0 for a in range(2,isqrt(p)+1)):
        raise ValueError('prime field required')
    A=[list(map(lambda x:index(x)%p,row)) for row in A]; n=len(A)
    if d<0 or d%2 or n!=d+4*len(w) or any(len(row)!=n for row in A):
        raise ValueError('ordered exterior/block carrier')
    if any(A[i][i] or any((A[i][j]+A[j][i])%p for j in range(i)) for i in range(n)):
        raise ValueError('alternating matrix required')
    return A,d,w,p


def pfaffian(A,p):
    """Skew elimination. The 0-by-0 Pfaffian equals one."""
    A=[list(row) for row in A]; f=1
    if len(A)%2:return 0
    while A:
        j=next((j for j in range(1,len(A)) if A[0][j]%p),None)
        if j is None:return 0
        if j!=1:
            A[j],A[1]=A[1],A[j]
            for row in A:row[j],row[1]=row[1],row[j]
            f=-f
        a=A[0][1]%p; f=f*a%p; z=pow(a,-1,p)
        A=[[(A[i][j]-(A[0][i]*A[1][j]-A[0][j]*A[1][i])*z)%p
            for j in range(2,len(A))] for i in range(2,len(A))]
    return f%p


def subset_value(A,exterior,weights,p):
    """Exact subset formula (exponential in block count), independent of Schur."""
    A,d,w,p=checked(A,exterior,weights,p); z=0
    for mask in range(1<<len(w)):
        keep=list(range(d)); c=1
        for i,v in enumerate(w):
            if mask>>i&1:c=c*v%p
            else:keep.extend(range(d+4*i,d+4*i+4))
        if c:z+=c*pfaffian([[A[i][j] for j in keep] for i in keep],p)
    return z%p


def eliminate_exterior(A,exterior,weights,p):
    """Maximal principal exterior pivot, keeping every unmatched zero mode.
    Return exact prefactor and residual; its exterior/exterior block is zero.
    Only exterior indices are permuted; quartic blocks stay unchanged.
    """
    A,d,w,p=checked(A,exterior,weights,p); f=1; order=list(range(len(A))); eliminated=[]
    while d:
        ij=next(((i,j) for i in range(d) for j in range(i+1,d) if A[i][j]),None)
        if ij is None:break
        i,j=ij; perm=[i,j]+[k for k in range(len(A)) if k not in ij]
        f=f*(-1 if (i+j-1)%2 else 1)%p
        A=[[A[a][b] for b in perm] for a in perm]; order=[order[a] for a in perm]
        a=A[0][1];f=f*a%p;z=pow(a,-1,p)
        A=[[(A[u][v]-(A[0][u]*A[1][v]-A[0][v]*A[1][u])*z)%p
            for v in range(2,len(A))] for u in range(2,len(A))]
        eliminated.extend(order[:2]);order=order[2:];d-=2
    assert all(not A[i][j] for i in range(d) for j in range(d))
    return {'factor':f,'matrix':A,'defect':d,'eliminated':tuple(eliminated),'remaining':tuple(order),'weights':w}


class Chart:
    """Actual columns and exact coordinates in their span."""
    def __init__(self,n,p):self.n=n;self.p=p;self.piv={};self.columns=[]
    def _reduce(self,v):
        p=self.p;r=[a%p for a in v];c=[0]*len(self.columns)
        if len(r)!=self.n:raise ValueError('column dimension')
        for i,(u,b) in sorted(self.piv.items()):
            x=r[i]
            if x:
                r=[(a-x*y)%p for a,y in zip(r,u)]
                for j,y in enumerate(b):c[j]=(c[j]+x*y)%p
        return r,c
    def coords(self,v):
        r,c=self._reduce(v);return None if any(r) else tuple(c)
    def add(self,v):
        p=self.p;r,c=self._reduce(v)
        if not any(r):return False
        i=next(j for j,a in enumerate(r) if a);z=pow(r[i],-1,p)
        self.piv[i]=(tuple(a*z%p for a in r),tuple((-a*z)%p for a in c)+(z,))
        self.columns.append(tuple(a%p for a in v));return True
    def __len__(self):return len(self.columns)


def inverse_det(M,p):
    n=len(M);A=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(M)];det=1
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]%p),None)
        if j is None:return None,0
        if j!=i:A[i],A[j]=A[j],A[i];det=-det
        a=A[i][i]%p;det=det*a%p;z=pow(a,-1,p);A[i]=[x*z%p for x in A[i]]
        for j in range(n):
            if i!=j and A[j][i]:
                z=A[j][i];A[j]=[(x-z*y)%p for x,y in zip(A[j],A[i])]
    return [row[n:] for row in A],det%p


def forced_quotient(residual,p):
    """Consume zero-mode linear forms, then restrict all other forms to the
    quotient. Returns None for an exact numeric vanishing certificate.
    Quartic terms become wedges of four projected forms, not disjoint blocks.
    """
    A=residual['matrix'];d=residual['defect'];w=residual['weights'];m=len(A)-d
    C=[row[d:] for row in A[:d]];H=Chart(m,p)
    for row in C:
        if not H.add(row):return None
    for i in range(m):H.add([int(i==j) for j in range(m)])
    inv,det=inverse_det(H.columns,p);assert inv is not None
    B=[row[d:] for row in inv];q=m-d;S=[row[d:] for row in A[d:]]
    SB=[[sum(S[i][j]*B[j][v] for j in range(m))%p for v in range(q)] for i in range(m)]
    Q=[[sum(B[i][u]*SB[i][v] for i in range(m))%p for v in range(q)] for u in range(q)]
    forms=[(a,tuple(tuple(B[i]) for i in range(4*j,4*j+4))) for j,a in enumerate(w)]
    factor=residual['factor']*det*(-1 if (d*(d-1)//2)%2 else 1)%p
    return {'factor':factor,'matrix':Q,'forms':forms,'free_dimension':q}


def sign(a,b):
    """Sign in theta_a wedge theta_b for disjoint ordered masks."""
    s=0
    while a:
        z=a&-a;a^=z;s^=(b&(z-1)).bit_count()&1
    return -1 if s else 1


def mul(A,B,p):
    C={}
    for a,x in A.items():
        for b,y in B.items():
            if a&b:continue
            t=a|b;c=(C.get(t,0)+sign(a,b)*x*y)%p
            if c:C[t]=c
            else:C.pop(t,None)
    return C


def wedge(rows,p):
    A={0:1}
    for row in rows:A=mul(A,{1<<i:x%p for i,x in enumerate(row) if x%p},p)
    return A


def exponential(A,forms,p):
    """Divided exponential via products of square-zero even factors.
    Each quartic is a decomposable wedge, so this also works in char 2/3.
    """
    E={0:1};n=len(A)
    for i in range(n):
        for j in range(i+1,n):
            a=A[i][j]%p
            if a:E=mul(E,{0:1,(1<<i)|(1<<j):a},p)
    for a,rows in forms:
        if a%p:
            Q={m:a*v%p for m,v in wedge(rows,p).items() if a*v%p};Q[0]=1
            E=mul(E,Q,p)
    return E


def projected_value(A,exterior,weights,p,max_variables=None):
    """Partial Schur + zero-mode quotient + exact reduced exterior arithmetic."""
    R=eliminate_exterior(A,exterior,weights,p);Q=forced_quotient(R,p)
    if Q is None:return {'value':0,'defect':R['defect'],'rank_rejection':True}
    q=Q['free_dimension']
    if max_variables is not None and q>max_variables:raise RuntimeError('exterior budget exhausted; unresolved')
    a=exponential(Q['matrix'],Q['forms'],p).get((1<<q)-1,0)
    return {'value':Q['factor']*a%p,'defect':R['defect'],'free_dimension':q,'rank_rejection':False}


def cancel_zero_modes(A,exterior,weights,p):
    """Replace every pair of zero exterior modes by one four-mode block.
    Its constant Pfaffian cancels its quartic weight, and the remaining
    signature is exactly the two forced linear forms with the proper sign.
    """
    A,d,w,p=checked(A,exterior,weights,p);m=len(A)-d
    if any(A[i][j] for i in range(d) for j in range(d)):raise ValueError('zero exterior required')
    b=2*d;N=b+m;T=[[0]*N for _ in range(N)]
    def setedge(i,j,a):T[i][j]=a%p;T[j][i]=-a%p
    for i in range(m):
        for j in range(i+1,m):setedge(b+i,b+j,A[d+i][d+j])
    for v in range(d//2):
        k=4*v;setedge(k,k+1,1);setedge(k+2,k+3,-1)
        for j in range(m):setedge(k,b+j,A[2*v][d+j]);setedge(k+1,b+j,-A[2*v+1][d+j])
    return T,(1,)*(d//2)+w


def rank_tree_value(A,exterior,weights,p,tree=None,max_width=None):
    """Evaluate with actual boundary-column charts on a supplied block tree.
    Every leaf is an exterior pair (no quartic) or a complete quartic block.
    Returns exact field value or raises on a rank cap. No symbolic zero claim.
    """
    A,d,w,p=checked(A,exterior,weights,p);n=len(A)
    groups=[tuple(range(i,i+2)) for i in range(0,d,2)]+[tuple(range(i,i+4)) for i in range(d,n,4)]
    if not groups:return {'value':1,'width':0,'chart_entries':1,'max_chart_entries':1,'joins':0}
    def balanced(L):
        if len(L)==1:return L[0]
        j=len(L)//2;return balanced(L[:j]),balanced(L[j:])
    tree=balanced(list(range(len(groups)))) if tree is None else tree
    seen=[];stats={'width':0,'chart_entries':0,'max_chart_entries':0,'joins':0}
    def prepare(t):
        if isinstance(t,int):
            if not 0<=t<len(groups):raise ValueError('tree leaf')
            seen.append(t);return groups[t]
        if not isinstance(t,tuple) or len(t)!=2:raise ValueError('binary tree')
        return prepare(t[0])+prepare(t[1])
    order=prepare(tree)
    if sorted(seen)!=list(range(len(groups))):raise ValueError('each block exactly once')
    def record(H,M):
        r=len(H);stats['width']=max(stats['width'],r);stats['chart_entries']+=1<<r
        stats['max_chart_entries']=max(stats['max_chart_entries'],1<<r)
        return M
    def chart(I):
        U=set(I);H=Chart(len(I),p)
        for j in range(n):
            if j not in U:H.add([A[i][j] for i in I])
        if max_width is not None and len(H)>max_width:raise RuntimeError('cut-rank budget exhausted; unresolved')
        return H
    def wedges(columns):
        Q=[{0:1}]
        for j,v in enumerate(columns):
            L={1<<i:a for i,a in enumerate(v) if a}
            Q.extend(mul(x,L,p) for x in Q[:1<<j])
        return Q
    def visit(t):
        if isinstance(t,int):
            I=groups[t];H=chart(I);q=len(I)
            local=[[A[i][j] for j in I] for i in I]
            forms=[] if t<d//2 else [(w[t-d//2],tuple(tuple(int(i==j) for j in range(q)) for i in range(q)))]
            P=exponential(local,forms,p);full=(1<<q)-1;M=[]
            for Q in wedges(H.columns):M.append(sum(a*P.get(full^b,0)*sign(full^b,b) for b,a in Q.items())%p)
            return I,H,record(H,M)
        I,L,F=visit(t[0]);J,R,G=visit(t[1]);U=I+J;H=chart(U);a,b=len(L),len(R);q=a+b
        # A[I,J] = L K R^t. L and R are the child actual column bases.
        X=[L.coords([A[i][j] for i in I]) for j in J];assert all(v is not None for v in X)
        K=[R.coords([x[i] for x in X]) for i in range(a)];assert all(v is not None for v in K)
        C={0:1}
        for i in range(a):
            for j in range(b):
                if K[i][j]:C=mul(C,{0:1,(1<<i)|(1<<(a+j)):K[i][j]},p)
        parent=[]
        for v in H.columns:
            x=L.coords(v[:len(I)]);y=R.coords(v[len(I):]);assert x is not None and y is not None
            parent.append(x+y)
        # Pair the cross exponential with both child moment functionals.
        mask=(1<<a)-1
        eff=[sum(c*sign(u,v)*F[(u|v)&mask]*G[(u|v)>>a] for u,c in C.items() if not u&v)%p for v in range(1<<q)]
        M=[sum(c*eff[v] for v,c in Q.items())%p for Q in wedges(parent)]
        stats['joins']+=1
        return U,H,record(H,M)
    U,H,M=visit(tree);assert len(H)==0 and U==order
    # Blocks have even cardinality, so their permutation has positive sign.
    return dict(stats,value=M[0])


def three_matching_graph(n,triples,marked=False):
    """3DM -> quartet-deletion matching, with exterior defect exactly 2.
    The quadratic graph is a disjoint union of stars. Marked variant closes
    the forced gate chain with a marked edge instead of two exterior points.
    All blocks have four distinct vertices. Returns unpaired simple edges.
    """
    n=index(n);T=tuple(tuple(map(index,t)) for t in triples)
    if n<1 or len(set(T))!=len(T) or any(len(t)!=3 or any(not 0<=a<n for a in t) for t in T):raise ValueError('3DM carrier')
    d=0 if marked else 2;k=3*n+len(T)
    def gate(i,j):return d+4*i+j
    def tr(i,j):return d+4*(3*n+i)+j
    E=[(gate(i,1),gate(i+1,0)) for i in range(3*n-1)]
    marker=(gate(0,0),gate(3*n-1,1)) if marked else None
    if marked:E.append(marker)
    else:E.extend(((0,gate(0,0)),(1,gate(3*n-1,1))))
    for i in range(n):E.append((gate(n+i,3),gate(2*n+i,3)))
    for j,(a,b,c) in enumerate(T):
        E.extend(((gate(a,2),tr(j,0)),(gate(n+b,2),tr(j,1)),(gate(2*n+c,2),tr(j,2)),(gate(a,3),tr(j,3))))
    return {'vertices':d+4*k,'exterior':d,'blocks':k,'edges':tuple(tuple(sorted(e)) for e in E),'marker':tuple(sorted(marker)) if marker else None}


def matrix_from_edges(n,edges,weights,p):
    A=[[0]*n for _ in range(n)]
    if len(edges)!=len(weights):raise ValueError('weight count')
    for (i,j),a in zip(edges,weights):
        if not 0<=i<j<n:raise ValueError('edge order')
        A[i][j]=(A[i][j]+a)%p;A[j][i]=-A[i][j]%p
    return A


def paired_cnf(n,clauses):
    """Tovey-style read-at-most-four CNF -> matching with disjoint pair locks.
    Returns reordered actual graph and bit-decoding indicator edges. The
    indicator for an offset-one bit is complemented via a two-midpoint path.
    """
    from capacity_boundary import compile_matching
    C=[tuple(map(index,c)) for c in clauses];occ=[[] for _ in range(n)]
    for i,c in enumerate(C):
        if len(c)!=3 or len({abs(a) for a in c})!=3 or any(not 1<=abs(a)<=n for a in c):raise ValueError('three distinct literals required')
        for j,a in enumerate(c):occ[abs(a)-1].append((i,j))
    if any(len(L)>4 for L in occ):raise ValueError('at most four occurrences')
    local=[list(c) for c in C];copies=[];s=0
    for L in occ:
        ids=[]
        for k in range(0,len(L),2):
            s+=1;ids.append(s-1)
            for i,j in L[k:k+2]:local[i][j]=s if C[i][j]>0 else -s
        copies.append(tuple(ids))
    G,ind=compile_matching(s,[(tuple(c),1,3,None) for c in local]);ind=list(ind)
    for j,(e,a) in enumerate(ind):
        if a:
            u,v=e;b=len(G);c=b+1;G.remove_edge(u,v);G.add_edges_from(((u,b),(b,c),(c,v)));ind[j]=((b,c),0)
    paired=[tuple(ind[j][0] for j in I) for I in copies if len(I)==2]
    ports=[v for pair in paired for e in pair for v in e]
    assert len(ports)==len(set(ports));outside=sorted(set(G)-set(ports));order=outside+ports;pos={v:i for i,v in enumerate(order)}
    locks={tuple(sorted(e)) for pair in paired for e in pair}
    E=tuple(sorted(tuple(sorted((pos[u],pos[v]))) for u,v in G.edges if tuple(sorted((u,v))) not in locks))
    return {'vertices':len(order),'exterior':len(outside),'blocks':len(paired),'edges':E,'copies':tuple(copies),'indicators':tuple(tuple(sorted(pos[v] for v in e)) for e,_ in ind)}


def positive_three_matching(n,triples,triple_weights=None):
    """Integer affine pencil for the POSITIVE 3DM generating polynomial.

    Double the sparse quadratic graph, use one common deletion choice per
    original quartet, and realize each eight-port lock by three quartets
    connected by two compulsory adjacent edges. Two cancellation blocks
    replace the four forced exterior vertices. All quartic weights are 1.
    At triple_weights=1, the pairing is exactly the number of 3D matchings.
    No random weight, finite-field rank inference or division is used.
    """
    T=tuple(tuple(map(index,t)) for t in triples);G=three_matching_graph(n,T)
    W=tuple(1 for _ in T) if triple_weights is None else tuple(map(index,triple_weights))
    if len(W)!=len(T):raise ValueError('triple weights')
    k=G['blocks'];N=8+12*k;A=[[0]*N for _ in range(N)]
    def put(i,j,a):
        assert i<j and not A[i][j]
        A[i][j]=a;A[j][i]=-a
    for b in (0,4):put(b,b+1,1);put(b+2,b+3,-1)
    ports=(0,1,2,5,6,9,10,11)
    for j in range(k):
        b=8+12*j;put(b+3,b+4,1);put(b+7,b+8,1)
    def lift(v,c):
        if v<2:return 4*c+v
        j,h=divmod(v-2,4);return 8+12*j+ports[4*c+h]
    weighted={(2+4*a+2,2+4*(3*n+j)):W[j] for j,(a,b,c) in enumerate(T)}
    for c in (0,1):
        for i,j in G['edges']:
            # The second row of each forced two-mode gadget changes sign.
            a=(weighted.get((i,j),1) if c==0 else 1)*(-1 if i==1 else 1)
            put(lift(i,c),lift(j,c),a)
    return A,(1,)*(N//4)
