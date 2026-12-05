"""Acquire integral difference frames of actual winding inequalities.

The auxiliary tree is reconstructed, not supplied. Finite frame recognition
uses the Geelen--Gerards graphic-matroid criterion, followed by exact signed
path realization. Lazy graph separation does not enumerate simple cycles.
A failed frame or failed exact LP certificate is UNRESOLVED, not infeasible.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd
from sympy import Matrix, symbols, Eq
from math import isfinite
from sympy.solvers.simplex import lpmax, lpmin, InfeasibleLPError, UnboundedLPError
from color_winding import difference_lift
from winding_acquisition import bellman, crt_base, dot, periods


class Refusal(Exception):
    pass


def primitive(a):
    g=gcd(*a)
    return tuple(x//g for x in a) if g else tuple(a)


class BinaryRows:
    """GF(2) equations with a separate augmented bit, exact consistency."""
    def __init__(self,n):self.n=n;self.rows={}
    def add(self,x,b):
        while x:
            k=x.bit_length()-1
            if k not in self.rows:self.rows[k]=(x,b);return True
            y,c=self.rows[k];x^=y;b^=c
        return b==0
    def copy(self):
        r=BinaryRows(self.n);r.rows=self.rows.copy();return r


def acquire_tree(h,supports):
    """An edge-labelled tree with precisely the requested path supports.

    Complete recognition for explicit supports. G1/G2 are the published
    Geelen--Gerards test. A maximal compatible family of two-edge paths
    then determines the line graph of a realizing tree.
    """
    import networkx as nx
    R=BinaryRows(h*h);S={frozenset(p) for p in supports};V=set(range(h))
    def bit(a,b):return 1<<(a*h+b)
    def admit(R,P):
        if len(P)<=1:return True
        b=min(P)
        for a in V-P:
            for c in P-{b}:
                if not R.add(bit(a,b)^bit(a,c),0):return False
        for a,b,c in combinations(sorted(P),3):
            z=bit(a,b)^bit(a,c)^bit(b,a)^bit(b,c)^bit(c,a)^bit(c,b)
            if not R.add(z,1):return False
        return True
    if any(not P<=V for P in S):raise ValueError('support carrier')
    for P in sorted(S,key=lambda p:(len(p),tuple(sorted(p)))):
        if not admit(R,P):return None
    L=nx.Graph();L.add_nodes_from(range(h))
    for a,b in combinations(range(h),2):
        P=frozenset((a,b))
        if P in S:L.add_edge(a,b);continue
        trial=R.copy()
        if admit(trial,P):R=trial;L.add_edge(a,b)
    # Maximal cliques of a tree line graph come from internal tree vertices.
    cliques=sorted({tuple(sorted({a,b}|(set(L[a])&set(L[b])))) for a,b in L.edges})
    endpoints=[[] for _ in V];n=len(cliques)
    for j,P in enumerate(cliques):
        for i in P:endpoints[i].append(j)
    E=[]
    for I in endpoints:
        if len(I)>2:raise AssertionError('graphic recognition reconstruction')
        while len(I)<2:I.append(n);n+=1
        E.append(tuple(sorted(I)))
    if not h:return ()
    T=nx.Graph();T.add_edges_from(E)
    assert n==h+1 and T.number_of_edges()==h and nx.is_tree(T)
    for P in S:
        if not P:continue
        H=nx.Graph();H.add_edges_from(E[i] for i in P)
        assert nx.is_connected(H) and max(dict(H.degree()).values())<=2
    return tuple(E)


def recover_frame(rows,h):
    """Recognize GL_h(Z) transformation to reduced directed incidence rows.
    Full-rank integer rows must be primitive; zero rows may be omitted.
    NO_FRAME refers ONLY to this finite representation, never its solutions.
    """
    rows=tuple(tuple(r) for r in rows)
    if any(len(r)!=h or any(type(v) is not int for v in r) or gcd(*r) not in (0,1) for r in rows):raise ValueError('primitive rows')
    if not h:return dict(status='FRAME',U=(),tree=(),normals=tuple(() for _ in rows))
    A=Matrix(rows);idx=A.T.rref()[1]
    if len(idx)!=h:return dict(status='NO_FRAME',reason='not full rank')
    B=A[list(idx),:];d=int(B.det())
    if abs(d)!=1:return dict(status='NO_FRAME',reason='nonunimodular actual basis',indices=tuple(idx),determinant=d)
    Binv=B.inv();S=A*Binv
    if any(v not in (-1,0,1) for v in S):return dict(status='NO_FRAME',reason='nonunit basis coefficients')
    S=tuple(tuple(map(int,S.row(i))) for i in range(len(rows)))
    supports=[tuple(i for i,a in enumerate(r) if a) for r in S];T=acquire_tree(h,supports)
    if T is None:return dict(status='NO_FRAME',reason='nongraphic binary support')
    # Fix the arbitrary orientation of every recovered tree edge. The row
    # and basis signs are determined by a bipartite parity consistency test.
    import networkx as nx
    adj=[[] for _ in range(h+len(rows))]
    D=Matrix(h,h,lambda i,j:int(T[i][1]==j+1)-int(T[i][0]==j+1))
    assert abs(D.det())==1
    for j,P in enumerate(supports):
        if not P:continue
        H=nx.Graph();H.add_edges_from((T[i][0],T[i][1],{'id':i}) for i in P)
        ends=sorted(v for v,d in H.degree if d==1);assert len(ends)==2
        W=nx.shortest_path(H,*ends)
        for u,v in zip(W,W[1:]):
            i=H[u][v]['id'];p=1 if (u,v)==T[i] else -1;c=S[j][i]*p
            adj[i].append((h+j,c));adj[h+j].append((i,c))
    signs={}
    for i in range(len(adj)):
        if i in signs:continue
        signs[i]=1;todo=[i]
        for a in todo:
            for b,c in adj[a]:
                x=signs[a]*c
                if b in signs:
                    if signs[b]!=x:return dict(status='NO_FRAME',reason='incompatible signed path representation')
                else:signs[b]=x;todo.append(b)
    U=Binv*Matrix.diag(*(signs[i] for i in range(h)))*D
    assert abs(U.det())==1 and all(v.q==1 for v in U)
    M=A*U;normals=tuple(tuple(map(int,M.row(i))) for i in range(len(rows)))
    assert all(is_difference(a) for a in normals)
    return dict(status='FRAME',U=tuple(tuple(map(int,U.row(i))) for i in range(h)),tree=T,normals=normals,actual_basis=tuple(idx))


def is_difference(a):
    return all(x in (-1,0,1) for x in a) and a.count(1)<=1 and a.count(-1)<=1


def difference_solve(F,rhs):
    h=len(F['U']);arcs=[]
    for i,(a,b) in enumerate(zip(F['normals'],rhs)):
        assert is_difference(a)
        u=next((j+1 for j,x in enumerate(a) if x==-1),0)
        v=next((j+1 for j,x in enumerate(a) if x==1),0)
        arcs.append((u,v,b,i))
    y,P=bellman(h+1,arcs)
    if P is not None:return dict(status='UNSAT',cycle=tuple(arcs[j][3] for j in P))
    y=[a-y[0] for a in y[1:]];k=tuple(dot(a,y) for a in F['U'])
    return dict(status='POINT',point=k)


class BoxSupport:
    """Exact support of the REAL source chart P={k: base+Kk in C[-1,1]^m}.

    Each bound comes with a dual upper bound AND a primal equality witness.
    The no-equality case uses box support directly. SymPy is a reference
    exact LP backend, not a polynomial-time implementation guarantee.
    """
    def __init__(self,B,base,basis):
        self.B=B;self.base=tuple(base);self.basis=tuple(tuple(x) for x in basis)
        r=len(base);h=len(basis);m=len(B['edges']);self.h=h;self.m=m
        if r!=len(B['target']) or any(len(v)!=r for v in basis):raise ValueError('lattice dimensions')
        if any(type(a) is not int for a in base) or any(type(a) is not int or a%6 for v in basis for a in v):raise ValueError('lattice carrier')
        if any((a-b)%6 for a,b in zip(base,crt_base(B))):raise ValueError('base congruence')
        C=Matrix(r,m,lambda i,j:B['columns'][j][i]);K=Matrix(r,h,lambda i,j:basis[j][i])
        piv=K.T.rref()[1]
        if len(piv)!=h:raise ValueError('basis dependence')
        self.piv=piv;self.inv=K[list(piv),:].inv() if h else Matrix(0,0,[])
        self.C=C;self.K=K
        Z=K.T.nullspace();H=Matrix(len(Z),r,lambda i,j:Z[i][j])
        self.H=tuple(tuple(map(Q,(H*C).row(i))) for i in range(len(Z)))
        self.d=tuple(Q(x) for x in H*Matrix(r,1,list(base)))
    def objective(self,a):
        w=[Q(0)]*len(self.base);v=Matrix(1,self.h,list(a))*self.inv
        for j,i in enumerate(self.piv):w[i]=Q(v[j])
        return tuple(sum(w[i]*self.B['columns'][j][i] for i in range(len(w))) for j in range(self.m)), -dot(w,self.base)
    def verify(self,a,R):
        c,k=self.objective(a);s=tuple(R['primal']);l=tuple(R['dual'])
        if len(s)!=self.m or len(l)!=len(self.H) or any(abs(x)>1 for x in s):return False
        if any(dot(row,s)!=b for row,b in zip(self.H,self.d)):return False
        upper=k+dot(l,self.d)+sum(abs(c[j]-sum(l[i]*row[j] for i,row in enumerate(self.H))) for j in range(self.m))
        return upper==k+dot(c,s)==R['maximum'] and R['bound']==upper.__floor__()
    def support(self,a):
        c,k=self.objective(a);H=self.H;d=self.d;m=self.m
        if not H:
            s=tuple(int(x>0)-int(x<0) for x in c);v=k+sum(map(abs,c));R=dict(primal=s,dual=(),maximum=v,bound=v.__floor__())
        else:
            # Numerical optimization is ONLY a proposal mechanism. Never
            # infer either a support value or infeasibility from its status.
            try:
                from scipy.optimize import linprog
                p=linprog([-float(x) for x in c],A_eq=[[float(x) for x in row] for row in H],b_eq=list(map(float,d)),bounds=[(-1,1)]*m,method='highs')
                if p.success:
                    for den in (10**4,10**7,10**10):
                        x=tuple(Q(float(v)).limit_denominator(den) for v in p.x)
                        l=tuple(Q(float(-v)).limit_denominator(den) for v in p.eqlin.marginals)
                        value=k+dot(c,x);R=dict(primal=x,dual=l,maximum=value,bound=value.__floor__())
                        if self.verify(a,R):return R
                raise Refusal('numerical proposal had no exact support receipt')
            except ImportError:pass
            except (ValueError,OverflowError):raise Refusal('numerical proposal outside carrier')
            s=symbols('s:'+str(m));l=symbols('l:'+str(len(H)));u=symbols('u:'+str(m))
            box=[v>=-1 for v in s]+[v<=1 for v in s]+[Eq(dot(row,s),b) for row,b in zip(H,d)]
            try:
                v,p=lpmax(dot(c,s)+k,box)
                x=tuple(Q(p.get(z,0)) for z in s)
                res=[c[j]-sum(l[i]*row[j] for i,row in enumerate(H)) for j in range(m)]
                # Recover a dual by complementary slackness at the actual
                # primal. This is smaller than an independent abs-value LP.
                conditions=[a>=0 if z==1 else a<=0 if z==-1 else Eq(a,0) for a,z in zip(res,x)]
                _,dual=lpmin(0,conditions)
            except (InfeasibleLPError,UnboundedLPError) as exc:raise Refusal('LP did not supply a certified optimum') from exc
            v=Q(v);R=dict(primal=x,dual=tuple(Q(dual.get(x,0)) for x in l),maximum=v,bound=v.__floor__())
        if not self.verify(a,R):raise Refusal('LP certificate replay failed')
        return R


def lazy_frame(B,base=None,basis=None,cap=None):
    """Learn only actual primitive simple-cycle normals. Exact SAT/UNSAT
    answers, and polynomial acquisition under the common network-frame
    promise with a polynomial exact LP backend. A frame miss refuses.
    """
    r=len(B['target']);base=crt_base(B) if base is None else tuple(base)
    basis=tuple(tuple(6*int(i==j) for i in range(r)) for j in range(r)) if basis is None else tuple(map(tuple,basis));h=len(basis)
    S=BoxSupport(B,base,basis);learned={};iterations=0;initial=0
    def learn(a):
        if a not in learned and any(a):learned[a]=S.support(a)
    try:
        for i in range(r):
            a=primitive(tuple(v[i] for v in basis));learn(a);learn(tuple(-x for x in a))
        initial=len(learned)
        while True:
            if cap is not None and iterations>=cap:return dict(status='UNRESOLVED',reason='round budget',normals=len(learned))
            rows=tuple(learned);F=recover_frame(rows,h)
            if F['status']!='FRAME':return dict(status='UNRESOLVED',reason='finite frame miss',obstruction=F,normals=len(learned),iterations=iterations)
            M=difference_solve(F,[learned[a]['bound'] for a in rows]);iterations+=1
            if M['status']=='UNSAT':
                cert=[(rows[i],learned[rows[i]]) for i in M['cycle']]
                assert all(sum(a[j] for a,_ in cert)==0 for j in range(h)) and sum(b['bound'] for _,b in cert)<0
                return dict(status='UNSAT',reason='acquired difference cut',certificate=tuple(cert),normals=len(rows),initial=initial,iterations=iterations)
            k=M['point'];t=tuple(base[i]+sum(v[i]*a for v,a in zip(basis,k)) for i in range(r));R=difference_lift(B,t)
            if R['status']=='SAT':
                R.update(period=t,point=k,normals=len(rows),initial=initial,iterations=iterations,frame=F)
                return R
            assert R['status']=='CUT'
            # Bellman--Ford supplies a directed simple negative cycle.
            W=R['cycle'];assert len({u for u,v,_,_,_ in W})==len(W)
            pos={e:i for i,e in enumerate(B['chords'])};w=[0]*r
            for u,v,c,e,sgn in W:
                if e in pos:w[pos[e]]+=sgn
            a=primitive(tuple(dot(w,v) for v in basis));assert dot(w,t)>len(W)
            if not any(a):return dict(status='UNSAT',reason='constant cycle cut',normal=tuple(w),walk=tuple(W),period=t,iterations=iterations)
            assert a not in learned  # tight support bound forbids repeated normal
            learn(a)
    except Refusal as exc:return dict(status='UNRESOLVED',reason=str(exc),normals=len(learned),iterations=iterations)


def bezout(a,b):
    """Return g>=0,u,v with ua+vb=g."""
    r,s=abs(a),abs(b);u,v=1,0;p,q=0,1
    while s:
        k=r//s;r,s=s,r-k*s;u,p=p,u-k*p;v,q=q,v-k*q
    return r,u*(1 if a>=0 else -1),v*(1 if b>=0 else -1)


def primitive_completion(a):
    """Unimodular U with a U=(1,0,...,0), using exact gcd column moves."""
    a=tuple(a);h=len(a)
    if gcd(*a)!=1:raise ValueError('primitive covector')
    z=list(a);U=[list(int(i==j) for j in range(h)) for i in range(h)]
    for j in range(1,h):
        x,y=z[0],z[j]
        if not y:continue
        g,p,q=bezout(x,y)
        for i in range(h):
            c,d=U[i][0],U[i][j];U[i][0]=p*c+q*d;U[i][j]=(-y//g)*c+(x//g)*d
        z[0]=g;z[j]=0
    if z[0]<0:
        for row in U:row[0]=-row[0]
    assert tuple(sum(a[i]*U[i][j] for i in range(h)) for j in range(h))==(1,)+(0,)*(h-1)
    assert abs(Matrix(U).det())==1
    return tuple(map(tuple,U))


def split_chart(base,basis,a,value):
    """Full lattice slice {base+Kk: a k=value}, no missing cosets."""
    U=primitive_completion(a);h=len(a);r=len(base)
    J=tuple(tuple(sum(basis[j][i]*U[j][l] for j in range(h)) for i in range(r)) for l in range(h))
    return tuple(b+value*x for b,x in zip(base,J[0])),J[1:]


def verify_empty(S,lam):
    return len(lam)==len(S.H) and dot(lam,S.d)>sum(abs(sum(lam[i]*row[j] for i,row in enumerate(S.H))) for j in range(S.m))


def empty_certificate(S):
    """Strict separating hyperplane for d outside H[-1,1]^m."""
    h=len(S.H);m=S.m
    if not h:return None
    try:
        from scipy.optimize import linprog
        A=[]
        for j in range(m):
            for sg in (1,-1):A.append([float(sg*row[j]) for row in S.H]+[-int(i==j) for i in range(m)])
        p=linprog([-float(x) for x in S.d]+[1]*m,A_ub=A,b_ub=[0]*(2*m),bounds=[(-1,1)]*h+[(0,None)]*m,method='highs')
        if p.success:
            for den in (10**4,10**7,10**10):
                lam=tuple(Q(float(x)).limit_denominator(den) for x in p.x[:h])
                if verify_empty(S,lam):return lam
        return None
    except ImportError:pass
    except (ValueError,OverflowError):return None
    l=symbols('l:'+str(h));u=symbols('u:'+str(m));c=[sum(l[i]*row[j] for i,row in enumerate(S.H)) for j in range(m)]
    try:
        v,p=lpmax(dot(l,S.d)-sum(u),[x>=-1 for x in l]+[x<=1 for x in l]+[u[j]>=a for j,a in enumerate(c)]+[u[j]>=-a for j,a in enumerate(c)])
    except (InfeasibleLPError,UnboundedLPError):return None
    lam=tuple(Q(p.get(x,0)) for x in l)
    return lam if verify_empty(S,lam) else None


def adaptive_frame(B,base=None,basis=None,cap=None):
    """Rank-decreasing support acquisition and lazy difference-frame solve.
    At every accepted slice retain both primal/dual receipts. The optional
    cap bounds rounds across slices. The integer chart is not assumed to be
    the full source lattice; all answers are conditional on the supplied chart.
    """
    r=len(B['target']);base=crt_base(B) if base is None else tuple(base)
    basis=tuple(tuple(6*int(i==j) for i in range(r)) for j in range(r)) if basis is None else tuple(map(tuple,basis));steps=[];iterations=0;total_normals=0
    while True:
        h=len(basis);S=BoxSupport(B,base,basis);learned={};sliced=False
        if not h:
            R=difference_lift(B,base)
            return dict(R,status='SAT' if R['status']=='SAT' else 'UNSAT',period=base,steps=tuple(steps),remaining=h,iterations=iterations,total_normals=total_normals)
        def learn(a):
            nonlocal total_normals
            if a not in learned and any(a):learned[a]=S.support(a);total_normals+=1
        def pair(a):
            learn(a);b=tuple(-x for x in a);learn(b)
        def interval(a):
            b=tuple(-x for x in a);lo=-learned[b]['bound'];hi=learned[a]['bound']
            return lo,hi
        try:
            # Initial directions bound the entire free chart.
            for i in range(r):
                a=primitive(tuple(v[i] for v in basis))
                if any(a):pair(a)
            while True:
                for a in tuple(learned):
                    lo,hi=interval(a)
                    if lo<=hi and lo!=hi:continue
                    record=dict(base=base,basis=basis,normal=a,lower=lo,upper=hi,
                        plus=learned[a],minus=learned[tuple(-x for x in a)])
                    if lo>hi:return dict(status='UNSAT',reason='empty exact integer support interval',certificate=record,steps=tuple(steps),remaining=h,iterations=iterations,total_normals=total_normals)
                    steps.append(record);base,basis=split_chart(base,basis,a,lo);sliced=True;break
                if sliced:break
                if cap is not None and iterations>=cap:return dict(status='UNRESOLVED',reason='round budget',steps=tuple(steps),remaining=h,iterations=iterations,total_normals=total_normals)
                rows=tuple(learned);F=recover_frame(rows,h)
                if F['status']!='FRAME':return dict(status='UNRESOLVED',reason='finite frame miss',obstruction=F,steps=tuple(steps),remaining=h,iterations=iterations,total_normals=total_normals)
                M=difference_solve(F,[learned[a]['bound'] for a in rows]);iterations+=1
                if M['status']=='UNSAT':
                    cert=tuple((rows[i],learned[rows[i]]) for i in M['cycle'])
                    assert all(sum(a[j] for a,_ in cert)==0 for j in range(h)) and sum(b['bound'] for _,b in cert)<0
                    return dict(status='UNSAT',reason='acquired difference cut',certificate=cert,base=base,basis=basis,steps=tuple(steps),remaining=h,iterations=iterations,total_normals=total_normals)
                k=M['point'];t=tuple(base[i]+sum(v[i]*a for v,a in zip(basis,k)) for i in range(r));R=difference_lift(B,t)
                if R['status']=='SAT':return dict(R,period=t,point=k,frame=F,steps=tuple(steps),remaining=h,iterations=iterations,total_normals=total_normals)
                W=R['cycle'];pos={e:i for i,e in enumerate(B['chords'])};w=[0]*r
                for u,v,c,e,sgn in W:
                    if e in pos:w[pos[e]]+=sgn
                a=primitive(tuple(dot(w,v) for v in basis));assert dot(w,t)>len(W)
                if not any(a):return dict(status='UNSAT',reason='constant cycle cut',normal=tuple(w),walk=tuple(W),period=t,steps=tuple(steps),remaining=h,iterations=iterations,total_normals=total_normals)
                assert a not in learned
                pair(a)
        except Refusal as exc:
            lam=empty_certificate(S)
            if lam is not None:return dict(status='UNSAT',reason='empty real chart',dual=lam,base=base,basis=basis,steps=tuple(steps),remaining=h,iterations=iterations,total_normals=total_normals)
            return dict(status='UNRESOLVED',reason=str(exc),steps=tuple(steps),remaining=h,iterations=iterations,total_normals=total_normals)
