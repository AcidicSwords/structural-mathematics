"""Three-colouring in integer winding coordinates.
Fixing the actual periods makes the entire fibre integral difference
constraints. The complete reference enumerates only free period coordinates;
it does not implement the fixed-integer-dimension Lenstra algorithm.
"""
from itertools import combinations, product
from fractions import Fraction
from color_syndrome import cycle_columns, integrate


def square_space(n,E,T,target):
    """Actual oriented square rows in fundamental-cycle coordinates.
    For an arbitrary gain target only BALANCED squares force period zero.
    """
    chord={e:j for j,e in enumerate(i for i in range(len(E)) if i not in set(T))};pos={e:i for i,e in enumerate(E)}
    adj=[set() for _ in range(n)]
    for u,v in E:adj[u].add(v);adj[v].add(u)
    R={};count=0
    for u,v in combinations(range(n),2):
        for a,b in combinations(sorted(adj[u]&adj[v]),2):
            if u>=min(a,b):continue # one choice of opposite pair per square
            z=[0]*len(target);Q=(u,a,v,b,u)
            for x,y in zip(Q,Q[1:]):
                i=pos[min(x,y),max(x,y)]
                if i in chord:z[chord[i]]+=1 if x<y else -1
            if sum(c*t for c,t in zip(z,target))%3:continue
            count+=1;z=list(map(Fraction,z))
            for j,w in sorted(R.items()):
                if z[j]:z=[x-z[j]*y for x,y in zip(z,w)]
            j=next((i for i,x in enumerate(z) if x),None)
            if j is None:continue
            z=tuple(x/z[j] for x in z)
            for i,w in tuple(R.items()):
                if w[j]:R[i]=tuple(x-w[j]*y for x,y in zip(w,z))
            R[j]=z
    return R,count


def chart(a,target=None):
    E,T,U,r=cycle_columns(a);t=(0,)*r if target is None else tuple(target)
    if len(t)!=r or any(x not in (0,1,2) for x in t):raise ValueError('syndrome target')
    Tset=set(T);N=tuple(j for j in range(len(E)) if j not in Tset)
    C=tuple(tuple(-1 if x==2 else x for x in u) for u in U)
    # forest depth mod 2 and roots
    adj=[[] for _ in a]
    for j in T:u,v=E[j];adj[u].append(v);adj[v].append(u)
    rho={};roots={}
    for i in range(len(a)):
        if i in rho:continue
        rho[i]=0;roots[i]=i;Q=[i]
        for u in Q:
            for v in adj[u]:
                if v not in rho:rho[v]=1-rho[u];roots[v]=i;Q.append(v)
    length=tuple(sum(abs(c[i]) for c in C) for i in range(r))
    R,count=square_space(len(a),E,T,t);free=tuple(i for i in range(r) if i not in R)
    return dict(n=len(a),edges=E,tree=T,chords=N,columns=C,target=t,length=length,
                rho=tuple(rho[i] for i in range(len(a))),roots=tuple(roots[i] for i in range(len(a))),
                square_rows=R,squares=count,homology=len(free),free=free)


def offset(B,period):
    a=[0]*len(B['edges'])
    for j,w in zip(B['chords'],period):a[j]=w
    return tuple(a)


def arcs(B,period):
    a=offset(B,period);rho=B['rho'];out=[]
    for e,(u,v) in enumerate(B['edges']):
        b=a[e]+rho[v]-rho[u]
        if b%2!=1:return None
        out.extend(((u,v,(1-b)//2,e,1),(v,u,(1+b)//2,e,-1)))
    return tuple(out)


def difference_lift(B,period):
    """Exact Bellman-Ford certificate, or signed tensions in the period fibre.
    On failure the recorded cycle has an actual negative sum of arc weights.
    """
    t=tuple(period);n=B['n']
    if len(t)!=len(B['target']) or any(type(x) is not int for x in t):raise ValueError('integer periods')
    A=arcs(B,t)
    if A is None:return dict(status='PARITY')
    d=[0]*n;pred=[None]*n
    for _ in range(n):
        last=None
        for i,(u,v,w,_,_) in enumerate(A):
            if d[v]>d[u]+w:d[v]=d[u]+w;pred[v]=i;last=v
        if last is None:break
    else:
        if n:
            v=last
            for _ in range(n):v=A[pred[v]][0]
            start=v;path=[]
            while True:
                j=pred[v];path.append(j);v=A[j][0]
                if v==start:break
            path=tuple(reversed(path));assert sum(A[j][2] for j in path)<0
            assert all(A[j][1]==A[k][0] for j,k in zip(path,path[1:]+path[:1]))
            return dict(status='CUT',cycle=tuple(A[j] for j in path),weight=sum(A[j][2] for j in path))
    d=tuple(d[i]-d[B['roots'][i]] for i in range(n));p=tuple(B['rho'][i]+2*d[i] for i in range(n));a=offset(B,t)
    s=tuple(a[e]+p[v]-p[u] for e,(u,v) in enumerate(B['edges']))
    assert all(x in (-1,1) for x in s)
    assert tuple(sum(x*c[i] for x,c in zip(s,B['columns'])) for i in range(len(t)))==t
    return dict(status='SAT',signs=s,potential=d)


def period_options(B):
    """One exact chart of the rational square constraints. Free coordinates
    are bounded integer windings. This is enumeration, not Lenstra.
    """
    t=B['target'];L=B['length'];R=B['square_rows'];F=B['free'];r=len(t)
    values=tuple(tuple(x for x in range(-L[i],L[i]+1) if x%2==L[i]%2 and x%3==t[i]) for i in F)
    for z in product(*values):
        w=[0]*r
        for i,x in zip(F,z):w[i]=x
        for i,row in R.items():w[i]=-sum(row[j]*w[j] for j in F)
        if any(x.denominator!=1 if isinstance(x,Fraction) else False for x in w):continue
        w=tuple(map(int,w))
        if any(abs(x)>L[i] or x%2!=L[i]%2 or x%3!=t[i] for i,x in enumerate(w)):continue
        yield w


def solve(a,target=None,cap=None):
    B=chart(a,target);tested=0;cuts=0;parity=0;last=None
    for t in period_options(B):
        if cap is not None and tested>=cap:return dict(status='UNRESOLVED',homology=B['homology'],tested=tested)
        tested+=1;R=difference_lift(B,t)
        if R['status']=='SAT':
            R.update(period=t,homology=B['homology'],cycle_rank=len(B['target']),squares=B['squares'],tested=tested,cuts=cuts)
            if not any(B['target']):R['colors']=integrate(len(a),B['edges'],B['tree'],tuple(x%3 for x in R['signs']))
            return R
        cuts+=R['status']=='CUT';parity+=R['status']=='PARITY';last=R
    return dict(status='UNSAT',homology=B['homology'],cycle_rank=len(B['target']),squares=B['squares'],tested=tested,cuts=cuts,parity=parity,last=last)


def fibre_moves(B,period,p,q):
    """Monotone cut shifts between any two rooted integer potentials of one
    actual feasible period fibre. Each shift preserves all inequalities.
    """
    A=arcs(B,period);p=list(p);q=tuple(q)
    def valid(x):return len(x)==B['n'] and all(x[v]<=x[u]+w for u,v,w,_,_ in A) and all(x[i]==0 for i in set(B['roots']))
    if A is None or not valid(p) or not valid(q):raise ValueError('infeasible fibre endpoint')
    out=[]
    for sign in (1,-1):
        while True:
            I=tuple(i for i in range(len(p)) if sign*(q[i]-p[i])>0)
            if not I:break
            for i in I:p[i]+=sign
            assert valid(p);out.append((sign,I))
    assert tuple(p)==q
    return tuple(out)


def optimal_fibre(B,period,vertex_costs=None,edge_costs=None):
    """Exact minimum-cut optimization in one winding fibre. vertex_costs[v]
    lists an arbitrary integer cost at each rooted height q_v=-n,...,n.
    edge_costs[e] gives the costs of sign -1,+1. No floating-point LP.
    """
    import networkx as nx
    t=tuple(period);R=difference_lift(B,t)
    if R['status']!='SAT':return R
    n=B['n'];E=B['edges'];A=arcs(B,t);a=offset(B,t);rho=B['rho']
    vc=[tuple(0 for _ in range(2*n+1)) for _ in range(n)] if vertex_costs is None else list(map(tuple,vertex_costs))
    ec=[(0,0)]*len(E) if edge_costs is None else list(map(tuple,edge_costs))
    if len(vc)!=n or len(ec)!=len(E) or any(len(v)!=2*n+1 for v in vc) or any(len(v)!=2 for v in ec) or any(type(x) is not int for v in vc+ec for x in v):raise ValueError('cost carrier')
    linear=[0]*n;constant=0
    for e,(u,v) in enumerate(E):
        b=a[e]+rho[v]-rho[u];c0,c1=ec[e];d=c1-c0
        constant+=c0+d*((b+1)//2);linear[v]+=d;linear[u]-=d
    G=nx.DiGraph();source='source';sink='sink';G.add_nodes_from((source,sink))
    def node(v,k):return source if k<=-n else sink if k>n else (v,k)
    W={(v,k):vc[v][k+n]-vc[v][k+n-1]+linear[v] for v in range(n) for k in range(-n+1,n+1)}
    constant+=sum(vc[v][0]-n*linear[v] for v in range(n));inf=1+sum(abs(w) for w in W.values())
    G.add_nodes_from(W)
    def link(u,v,c):
        if u==v or not c:return
        G.add_edge(u,v,capacity=c+(G[u][v]['capacity'] if G.has_edge(u,v) else 0))
    for u,w in W.items():
        if w>=0:link(u,sink,w)
        else:link(source,u,-w);constant+=w
    for v in range(n):
        for k in range(-n+1,n+1):link(node(v,k),node(v,k-1),inf)
    for u,v,c,_,_ in A:
        for k in range(-n,n+1):link(node(v,k),node(u,k-c),inf)
    for v in set(B['roots']):
        for k in range(-n+1,n+1):
            if k<=0:link(source,node(v,k),inf)
            else:link(node(v,k),sink,inf)
    val,(S,T)=nx.minimum_cut(G,source,sink);assert val<inf
    q=tuple(-n+sum((v,k) in S for k in range(-n+1,n+1)) for v in range(n))
    assert all(q[v]<=q[u]+c for u,v,c,_,_ in A) and all(q[i]==0 for i in set(B['roots']))
    s=tuple(a[e]+rho[v]-rho[u]+2*(q[v]-q[u]) for e,(u,v) in enumerate(E));assert all(x in (-1,1) for x in s)
    cost=sum(vc[v][q[v]+n] for v in range(n))+sum(ec[e][int(x==1)] for e,x in enumerate(s))
    assert cost==constant+val
    return dict(status='SAT',signs=s,potential=q,cost=cost,cut_value=val,offset_cost=constant,thresholds=len(W))


def winding_lattice(B):
    """Exact Smith chart t=t0+K*z for all balanced-square/congruence periods.
    The SymPy routine is a reference, not a claimed polynomial bit bound
    for that particular Smith implementation. No bounds/colour test here.
    """
    from math import lcm
    from sympy import ZZ
    from sympy.polys.matrices import DomainMatrix
    from sympy.polys.matrices.normalforms import smith_normal_decomp
    r=len(B['target']);t0=tuple(next(a for a in range(6) if a%2==k%2 and a%3==t) for k,t in zip(B['length'],B['target']))
    Q=[];rhs=[]
    for i,row in sorted(B['square_rows'].items()):
        d=lcm(*(x.denominator for x in row));w=tuple(int(d*x) for x in row);z=-sum(x*y for x,y in zip(w,t0))
        if z%6:return None
        Q.append(w);rhs.append(z//6)
    k=len(Q)
    if not k:return t0,tuple(tuple(6*int(i==j) for i in range(r)) for j in range(r))
    A=DomainMatrix([[ZZ(x) for x in row] for row in Q],(k,r),ZZ)
    D,U,V=smith_normal_decomp(A);assert D==U*A*V
    d=D.to_list();u=U.to_list();v=V.to_list();b=[sum(int(a)*c for a,c in zip(row,rhs)) for row in u];y=[0]*r
    for i in range(k):
        a=int(d[i][i]);assert a
        if b[i]%a:return None
        y[i]=b[i]//a
    base=tuple(t0[i]+6*sum(int(v[i][j])*y[j] for j in range(r)) for i in range(r));K=tuple(tuple(6*int(v[i][j]) for i in range(r)) for j in range(k,r))
    assert all(sum(a*b for a,b in zip(row,base))==0 for row in Q)
    assert all(sum(a*b for a,b in zip(row,z))==0 for row in Q for z in K)
    assert len(K)==B['homology']
    return base,K
