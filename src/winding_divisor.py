"""Exact fixed-divisor circulation separation in an acquired winding chart.
Closed walks may be combined across disconnected supports. A pass refers to
this one modulus; it is not an integer-feasibility or full-closure certificate.
"""
from fractions import Fraction as Q
from heapq import heappop, heappush
from winding_acquisition import bellman, crt_base, dot


def source_arcs(B,base,basis):
    r=len(B['target']);h=len(basis);pos={e:i for i,e in enumerate(B['chords'])};A=[]
    if len(base)!=r or any(type(x) is not int for x in base) or any((x-y)%6 for x,y in zip(base,crt_base(B))) or any(len(v)!=r or any(type(x) is not int or x%6 for x in v) for v in basis):raise ValueError('lattice carrier')
    for e,(u,v) in enumerate(B['edges']):
        i=pos.get(e);b=(base[i] if i is not None else 0)+B['rho'][v]-B['rho'][u];assert b%2
        L=tuple(-w[i]//2 if i is not None else 0 for w in basis);a=(1-b)//2
        A.extend(((u,v,a,L,e,1),(v,u,1-a,tuple(-x for x in L),e,-1)))
    return tuple(A)


def receipt(A,z,d,walks,ordinary=False):
    F=[A[i] for W in walks for i in W];h=len(z)
    a=sum(x[2] for x in F);L=tuple(sum(x[3][i] for x in F) for i in range(h));value=a+dot(L,z)
    if ordinary:mod=1
    else:mod=d
    # The ordinary cut need not obey the selected divisor; d=1 is valid.
    assert all(x%mod==0 for x in L) and value<a%mod
    return dict(status='CUT',kind='ordinary' if ordinary else 'divisor',walks=tuple(map(tuple,walks)),constant=a,variation=L,divisor=mod,residue=a%mod,normal=tuple(-x//mod for x in L),bound=a//mod,value=value)


def verify_divisor_cut(B,base,basis,z,R):
    if R.get('status')!='CUT' or not R.get('walks'):return False
    A=source_arcs(B,base,basis);d=R['divisor'];z=tuple(map(Q,z))
    if type(d) is not int or d<1 or len(z)!=len(basis):return False
    ids=[]
    for W in R['walks']:
        if not W or any(type(i) is not int or not 0<=i<len(A) for i in W):return False
        if any(A[i][1]!=A[j][0] for i,j in zip(W,W[1:]+W[:1])):return False
        ids.extend(W)
    a=sum(A[i][2] for i in ids);L=tuple(sum(A[i][3][j] for i in ids) for j in range(len(z)))
    return (all(x%d==0 for x in L) and a+dot(L,z)<a%d and R['constant']==a and R['variation']==L and R['residue']==a%d and R['normal']==tuple(-x//d for x in L) and R['bound']==a//d and R['value']==a+dot(L,z))


def divisor_separator(B,base,basis,z,d,cap=100000):
    """Separate all balanced nonnegative integer arc multisets with
    L=0 mod d, using graph-lift then group min-plus closure.
    Budget refusal is UNRESOLVED. The actual group can be much smaller
    than its ambient (Z/d)^(rank+1) due to cycle gauge and reachability.
    """
    if type(d) is not int or d<1:raise ValueError('positive divisor required')
    z=tuple(map(Q,z));h=len(basis);n=B['n'];A=source_arcs(B,base,basis)
    if len(z)!=h:raise ValueError('candidate dimension')
    G=[(u,v,a+dot(L,z),i) for i,(u,v,a,L,e,k) in enumerate(A)];p,W=bellman(n,G)
    if W is not None:return receipt(A,z,d,(W,),True)
    if d==1:return dict(status='PASS',states=0,labels=1)
    def add(a,b):return tuple((x+y)%d for x,y in zip(a,b))
    zero=(0,)*(h+1);labels=[tuple(x%d for x in (*L,a)) for u,v,a,L,e,k in A]
    # A forest gauge clears every chosen positive tree traversal. This
    # changes no closed-walk label or total flow label.
    T=set(B['tree']);adj=[[] for _ in range(n)]
    for i,(u,v,a,L,e,k) in enumerate(A):
        if e in T:adj[u].append((v,i))
    pot={}
    for r in range(n):
        if r in pot:continue
        pot[r]=zero;todo=[r]
        for u in todo:
            for v,i in adj[u]:
                if v not in pot:pot[v]=add(pot[u],labels[i]);todo.append(v)
    adj=[[] for _ in range(n)]
    for i,(u,v,w,_) in enumerate(G):
        l=tuple((x+y-t)%d for x,y,t in zip(labels[i],pot[u],pot[v]));c=w+p[u]-p[v];assert c>=0
        adj[u].append((v,l,c,i))
    # Every violating multiset has total reduced cost < d-1 or < d; each
    # constituent closed walk is nonnegative and costs < d-1 as well.
    cheapest={};states=0
    for s in range(n):
        start=(s,zero);dist={start:Q(0)};prev={};heap=[(Q(0),start)]
        while heap:
            c,node=heappop(heap)
            if c!=dist[node]:continue
            u,l=node;states+=1
            if cap is not None and states>cap:return dict(status='UNRESOLVED',reason='state budget',states=states)
            if u==s and l!=zero and (l not in cheapest or c<cheapest[l][0]):
                path=[];x=node
                while x!=start:x,i=prev[x];path.append(i)
                cheapest[l]=(c,tuple(reversed(path)))
            for v,b,w,i in adj[u]:
                nc=c+w
                if nc>=d-1:continue
                q=(v,add(l,b))
                if q not in dist or nc<dist[q]:dist[q]=nc;prev[q]=(node,i);heappush(heap,(nc,q))
    # Actual generators are shortest closed walks of each attained label.
    # Their group shortest paths combine even disconnected circulations.
    dist={zero:Q(0)};prev={};heap=[(Q(0),zero)];joined=0
    while heap:
        c,l=heappop(heap)
        if c!=dist[l]:continue
        joined+=1
        if cap is not None and states+joined>cap:return dict(status='UNRESOLVED',reason='group budget',states=states+joined)
        if not any(l[:-1]) and c<l[-1]:
            W=[];x=l
            while x!=zero:x,w=prev[x];W.append(w)
            R=receipt(A,z,d,tuple(reversed(W)));R.update(states=states+joined,labels=len(cheapest));assert verify_divisor_cut(B,base,basis,z,R);return R
        for b,(v,W) in cheapest.items():
            q=add(l,b);w=c+v
            if w<d-1 and (q not in dist or w<dist[q]):dist[q]=w;prev[q]=(l,W);heappush(heap,(w,q))
    return dict(status='PASS',states=states+joined,labels=len(cheapest))
