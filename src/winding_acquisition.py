"""Exact integer-period acquisition: rounded cycle separation, verified
simultaneous rounding, and partial-fibre implicational completion.
All arithmetic in certificates is integral or Fraction. UNRESOLVED is not NO.
Uses the OG.15 chart; fixed periods are indexed by fundamental chords.
"""
from fractions import Fraction as Q
from heapq import heappush, heappop
from itertools import product
from color_winding import chart, offset, difference_lift
from color_syndrome import integrate


def dot(a,b):return sum(x*y for x,y in zip(a,b))
def periods(B,s):return tuple(sum(x*c[i] for x,c in zip(s,B['columns'])) for i in range(len(B['target'])))

def bellman(n,arcs):
    """arcs (u,v,weight,...); exact negative-cycle witness or potentials."""
    d=[0]*n;pred=[None]*n
    for _ in range(n):
        last=None
        for i,(u,v,w,*_) in enumerate(arcs):
            if d[v]>d[u]+w:d[v]=d[u]+w;pred[v]=i;last=v
        if last is None:return d,None
    if not n:return d,None
    v=last
    for _ in range(n):v=arcs[pred[v]][0]
    root=v;P=[]
    while True:
        i=pred[v];P.append(i);v=arcs[i][0]
        if v==root:break
    P=tuple(reversed(P));assert sum(arcs[i][2] for i in P)<0
    return None,P


def crt_base(B):
    return tuple(next(x for x in range(6) if x%2==l%2 and x%3==t) for l,t in zip(B['length'],B['target']))


def rounded_separator(B,t):
    """Separate ALL residue-rounded simple directed cycle inequalities.
    At a real candidate t, use real arc costs w(t)=(1 +/- b_e(t))/2.
    Their integer-chart residues w(t0) mod 3 are fixed. A violating walk
    is returned as an exact linear cut in t, not an UNSAT assertion.
    """
    t=tuple(map(Q,t));n=B['n'];r=len(B['target'])
    if len(t)!=r:raise ValueError('period dimension')
    a=offset(B,t);a0=offset(B,crt_base(B));rho=B['rho'];A=[]
    for e,(u,v) in enumerate(B['edges']):
        b=a[e]+rho[v]-rho[u];b0=a0[e]+rho[v]-rho[u]
        assert b0%2==1
        for x,y,k in ((u,v,1),(v,u,-1)):
            A.append((x,y,(1-k*b)/2,((1-k*b0)//2)%3,e,k))
    d,P=bellman(n,A)
    def cut(P,kind):
        # arc sum=(len(P)-sum(k*a_e))/2 on closed walk.
        W=tuple(A[i] for i in P);r0=sum(w[3] for w in W)%3
        c=[0]*r;pos={e:i for i,e in enumerate(B['chords'])}
        for u,v,w,b,e,k in W:
            if e in pos:c[pos[e]]+=k
        bound=len(P)-2*r0
        assert all(x[1]==y[0] for x,y in zip(W,W[1:]+W[:1]))
        assert dot(c,t)>bound
        return dict(status='CUT',kind=kind,walk=W,normal=tuple(c),bound=bound,residue=r0)
    if P is not None:return cut(P,'ordinary')
    # All reduced costs are nonnegative. Dijkstra on residue-lifted graph.
    adj=[[] for _ in range(n)]
    for i,(u,v,w,b,e,k) in enumerate(A):
        z=w+d[u]-d[v];assert z>=0;adj[u].append((v,b,z,i))
    for s in range(n):
        start=3*s;dist={start:Q(0)};pre={};heap=[(Q(0),start)]
        while heap:
            val,q=heappop(heap)
            if val!=dist[q]:continue
            u,b=divmod(q,3)
            if u==s and b and val<b:
                P=[];cur=q
                while cur!=start:cur,i=pre[cur];P.append(i)
                return cut(tuple(reversed(P)),'residue')
            if val>=2:continue
            for v,c,z,i in adj[u]:
                q1=3*v+(b+c)%3;v1=val+z
                if q1 not in dist or v1<dist[q1]:dist[q1]=v1;pre[q1]=(q,i);heappush(heap,(v1,q1))
    return dict(status='PASS')


def verify_cycle_cut(B,t,R):
    """Independent arithmetic replay of a rounded closed-walk inequality."""
    if R.get('status')!='CUT' or not R['walk']:return False
    W=R['walk'];r=len(B['target']);a0=offset(B,crt_base(B));rho=B['rho'];c=[0]*r;pos={e:i for i,e in enumerate(B['chords'])};z=0
    for u,v,w,b,e,k in W:
        if not 0<=e<len(B['edges']) or k not in (-1,1):return False
        if (u,v)!=(B['edges'][e] if k==1 else B['edges'][e][::-1]):return False
        x,y=B['edges'][e];z+=(1-k*(a0[e]+rho[y]-rho[x]))//2
        if e in pos:c[pos[e]]+=k
    return (all(x[1]==y[0] for x,y in zip(W,W[1:]+W[:1])) and tuple(c)==R['normal'] and
            len(W)-2*(z%3)==R['bound'] and dot(c,t)>R['bound'])


def round_chart(B,base,basis,representatives,centre=None):
    """Exact shared-capacity rounding certificate for a supplied lattice
    t=base+sum_j k_j basis[j], where every basis vector is divisible by 6.
    representatives[j] is a rational edge lift of basis[j].
    The centre is a feasible REAL coefficient vector, default C*s=0.
    A pass gives a true admissible period and witness, a miss is unresolved.
    """
    raw=tuple(map(Q,base));rawK=tuple(tuple(map(Q,v)) for v in basis)
    if any(x.denominator!=1 for x in raw) or any(x.denominator!=1 for v in rawK for x in v):raise ValueError('integer lattice carrier')
    base=tuple(map(int,raw));K=tuple(tuple(map(int,v)) for v in rawK);U=tuple(tuple(map(Q,v)) for v in representatives);r=len(B['target']);m=len(B['edges']);h=len(K)
    if len(base)!=r or len(U)!=h or any(len(v)!=r or any(x%6 for x in v) for v in K) or any(len(v)!=m for v in U):raise ValueError('rounding carrier')
    if any(x%2!=l%2 or x%3!=t for x,l,t in zip(base,B['length'],B['target'])):raise ValueError('base congruence')
    if any(periods(B,v)!=w for v,w in zip(U,K)):raise ValueError('not a lift of basis')
    if centre is None:
        if h:
            from sympy import Matrix
            try:y=Matrix(r,h,lambda i,j:K[j][i]).gauss_jordan_solve(Matrix([-v for v in base]))[0]
            except ValueError:return dict(status='UNRESOLVED',reason='zero outside real chart')
            k=tuple(Q(x) for x in y)
        elif any(base):return dict(status='UNRESOLVED',reason='zero outside real chart')
        else:k=()
        s=(Q(0),)*m
    else:k,s=tuple(map(Q,centre[0])),tuple(map(Q,centre[1]))
    if len(k)!=h or len(s)!=m or periods(B,s)!=tuple(base[i]+sum(k[j]*K[j][i] for j in range(h)) for i in range(r)):raise ValueError('centre chart')
    load=tuple(abs(s[e])+sum(abs(v[e]) for v in U)/2 for e in range(m))
    if any(v>1 for v in load):return dict(status='UNRESOLVED',reason='capacity',maximum=max(load,default=Q(0)))
    z=tuple((x+Q(1,2)).__floor__() for x in k);t=tuple(base[i]+sum(z[j]*K[j][i] for j in range(h)) for i in range(r))
    s1=tuple(s[e]+sum((z[j]-k[j])*U[j][e] for j in range(h)) for e in range(m))
    assert all(abs(v)<=1 for v in s1) and periods(B,s1)==t
    R=difference_lift(B,t);assert R['status']=='SAT'
    R.update(period=t,rounded=h,maximum=max(load,default=Q(0)),fractional_lift=s1)
    if not any(B['target']):R['colors']=integrate(B['n'],B['edges'],B['tree'],tuple(x%3 for x in R['signs']))
    return R


class Implications:
    """A 2-CNF with paired literal ids 2*i,2*i+1 and constants -1 true,-2 false."""
    def __init__(self,n):self.n=n;self.edges=set();self.failed=False;self.reach=None
    @staticmethod
    def neg(a):return a^1 if a>=0 else -3-a
    def clause(self,a,b):
        if a==-1 or b==-1 or (a>=0 and b==self.neg(a)):return
        if a==-2:a=b
        if b==-2:b=a
        if a==-2 and b==-2:self.failed=True;return
        self.edges.add((self.neg(a),b));self.edges.add((self.neg(b),a));self.reach=None
    def implies(self,a,b):self.clause(self.neg(a),b)
    def close(self):
        """Compute SCC and transitive closure on its condensation, actual bitsets."""
        import networkx as nx
        G=nx.DiGraph();G.add_nodes_from(range(2*self.n));G.add_edges_from(self.edges)
        SCC=list(nx.strongly_connected_components(G));pos={v:i for i,S in enumerate(SCC) for v in S}
        if self.failed or any(pos[2*i]==pos[2*i+1] for i in range(self.n)):return False
        H=nx.DiGraph();H.add_nodes_from(range(len(SCC)));H.add_edges_from((pos[u],pos[v]) for u,v in self.edges if pos[u]!=pos[v]);order=list(nx.topological_sort(H));R=[0]*len(SCC)
        for u in reversed(order):
            x=sum(1<<i for i in SCC[u])
            for v in H[u]:x|=R[v]
            R[u]=x
        self.reach=tuple(R[pos[v]] for v in range(2*self.n));rank={v:i for i,v in enumerate(order)}
        self.model=tuple(rank[pos[2*i]]>rank[pos[2*i+1]] for i in range(self.n))
        assert all((self.model[u//2]!=(u%2==1)) <= (self.model[v//2]!=(v%2==1)) for u,v in self.edges)
        return True
    def compatible(self,pins):
        if self.reach is None:raise ValueError('close first')
        if -2 in pins:return False
        P=tuple(p for p in pins if p>=0)
        return all(not (self.reach[u]>>(v^1)&1) for u in P for v in P)
    def entailed(self,a,b):
        """Whether clause (a or b) follows from current satisfiable 2-CNF."""
        return not self.compatible((self.neg(a),self.neg(b)))


def complete_partial(B,fixed=None,max_rounds=None):
    """Fix only supplied fundamental periods. Work on all remaining windings
    simultaneously with exact local pair projections into threshold 2-CNF.
    SAT/UNSAT sound; UNRESOLVED if the implication hull stalls. No branching.
    """
    fixed={} if fixed is None else dict(fixed);n=B['n'];E=B['edges'];rho=B['rho'];root=B['roots'];r=len(B['target']);m=len(E)
    if any(not 0<=i<r or type(t) is not int or t%2!=B['length'][i]%2 or t%3!=B['target'][i] for i,t in fixed.items()):raise ValueError('fixed period')
    # Build a real integral difference fibre for the tree + fixed chords.
    H={e:0 for e in B['tree']};H.update((B['chords'][i],t) for i,t in fixed.items());arcs=[]
    for e,a in H.items():
        u,v=E[e];b=a+rho[v]-rho[u];assert b%2
        arcs.extend(((u,v,(1-b)//2),(v,u,(1+b)//2)))
    d,P=bellman(n,arcs)
    if P is not None:return dict(status='UNSAT',reason='fixed fibre',cycle=P,arcs=tuple(arcs))
    # Exact attainable unary intervals: shortest paths to/from component root.
    adj=[[] for _ in range(n)];rev=[[] for _ in range(n)]
    for u,v,w in arcs:
        a=w+d[u]-d[v];assert a>=0;adj[u].append((v,a));rev[v].append((u,a))
    def ds(s,A):
        D={s:0};heap=[(0,s)]
        while heap:
            x,u=heappop(heap)
            if D[u]!=x:continue
            for v,w in A[u]:
                y=x+w
                if v not in D or y<D[v]:D[v]=y;heappush(heap,(y,v))
        return D
    L=[None]*n;U=[None]*n
    for s in sorted(set(root)):
        F=ds(s,adj);R=ds(s,rev)
        for v in F:U[v]=F[v]-d[s]+d[v];L[v]=-R[v]+d[v]-d[s]
    assert all(-n<=l<=u<=n for l,u in zip(L,U))
    start=[];N=0
    for l,u in zip(L,U):start.append(N);N+=u-l
    def ge(v,k):return -1 if k<=L[v] else -2 if k>U[v] else 2*(start[v]+k-L[v]-1)
    def neg(x):return Implications.neg(x)
    def pin(v,k):return (ge(v,k),neg(ge(v,k+1)))
    S=Implications(N)
    for v in range(n):
        for k in range(L[v]+1,U[v]+1):S.implies(ge(v,k),ge(v,k-1))
    for u,v,w in arcs:
        for k in range(L[v],U[v]+1):S.implies(ge(v,k),ge(u,k-w))
    left=[(i,e) for i,e in enumerate(B['chords']) if i not in fixed];checks=rounds=added=0
    while True:
        if not S.close():return dict(status='UNSAT',reason='implications',rounds=rounds,clauses=len(S.edges),tests=checks)
        q=tuple(L[v]+sum(S.model[start[v]+j] for j in range(U[v]-L[v])) for v in range(n));assert all(q[v]<=q[u]+w for u,v,w in arcs)
        p=tuple(rho[v]+2*q[v] for v in range(n))
        def allowed(i,e,x,y):
            u,v=E[e];return (B['target'][i]+rho[v]-rho[u]+2*(y-x))%3!=0
        # An actual model is a complete certificate; don't wait for closure.
        if all(allowed(i,e,q[E[e][0]],q[E[e][1]]) for i,e in left):
            s=[]
            for e,(u,v) in enumerate(E):
                if e in H:s.append(H[e]+p[v]-p[u])
                else:
                    i=B['chords'].index(e);a=(B['target'][i]+p[v]-p[u])%3;s.append(1 if a==1 else -1)
            t=periods(B,s);assert all(x in (-1,1) for x in s) and tuple(x%3 for x in t)==B['target'] and all(t[i]==v for i,v in fixed.items())
            R=dict(status='SAT',period=t,signs=tuple(s),potential=q,rounds=rounds,tests=checks,thresholds=N,unfixed=len(left),added=added,max_residual_width=max((U[v]-L[v] for i,e in left for v in E[e]),default=0))
            if not any(B['target']):R['colors']=integrate(n,E,B['tree'],tuple(x%3 for x in s))
            return R
        if max_rounds is not None and rounds>=max_rounds:return dict(status='UNRESOLVED',reason='round cap',rounds=rounds,tests=checks,thresholds=N,added=added)
        # For every residual edge get EXACT pairs attained in the current 2CNF.
        # Their allowed subset admits unary + threshold-pair hull constraints.
        # Batch only genuinely new consequences of the pre-round formula.
        learn=set()
        def emit(a,b):
            if not S.entailed(a,b):learn.add(tuple(sorted((a,b))))
        for i,e in left:
            u,v=E[e];R=[]
            for x in range(L[u],U[u]+1):
                for y in range(L[v],U[v]+1):
                    checks+=1
                    if allowed(i,e,x,y) and S.compatible(pin(u,x)+pin(v,y)):R.append((x,y))
            if not R:return dict(status='UNSAT',reason='empty actual pair',edge=e,rounds=rounds,tests=checks,added=added)
            for j,w,z in ((0,u,v),(1,v,u)):
                present={a[j] for a in R}
                for x in range(L[w],U[w]+1):
                    if x not in present:emit(neg(ge(w,x)),ge(w,x+1))
                # The tight min/max of the other endpoint under each literal
                # implies every binary clause concerning the two endpoints.
                for k in range(L[w]+1,U[w]+1):
                    for b in (True,False):
                        lit=ge(w,k) if b else neg(ge(w,k));values=[a[1-j] for a in R if (a[j]>=k)==b]
                        if not values:emit(neg(lit),neg(lit))
                        else:emit(neg(lit),ge(z,min(values)));emit(neg(lit),neg(ge(z,max(values)+1)))
        if not learn:return dict(status='UNRESOLVED',reason='nonbijunctive residual',rounds=rounds,tests=checks,thresholds=N,added=added)
        for a,b in learn:S.clause(a,b)
        rounds+=1;added+=len(learn)


def star_complete(B,fixed=None):
    """Exact completion if the free chords in each biconnected block have
    a common endpoint. No enumeration or LP solver. The other fundamental
    periods must be fixed to integers of the correct CRT class.
    """
    import networkx as nx
    fixed={} if fixed is None else dict(fixed);r=len(B['target']);n=B['n'];E=B['edges'];rho=B['rho'];base=list(crt_base(B));ch={e:i for i,e in enumerate(B['chords'])}
    for i,t in fixed.items():
        if not 0<=i<r or type(t) is not int or (t-base[i])%6:raise ValueError('fixed period')
        base[i]=t
    off=offset(B,base);G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(E);index={e:i for i,e in enumerate(E)};blocks=[]
    for F in nx.biconnected_component_edges(G):
        es=tuple(index[min(u,v),max(u,v)] for u,v in F);free=tuple(e for e in es if e in ch and ch[e] not in fixed)
        if not free:continue
        S=set(E[free[0]])
        for e in free:S.intersection_update(E[e])
        if not S:return dict(status='UNRESOLVED',reason='nonstar block',edges=free)
        blocks.append((es,free,min(S)))
    t=base[:];total_constraints=0;eliminated=0;receipts=[]
    for es,free,v in blocks:
        F=set(free);X={e:i+1 for i,e in enumerate(free)};arcs=[];ports=[];V=set()
        for e in es:
            a,b=E[e];V.update((a,b));w=(1-off[e]-rho[b]+rho[a])//2;assert (off[e]+rho[b]-rho[a])%2
            if v in (a,b):
                u=b if a==v else a;k=1 if a==v else -1;c=w if k==1 else 1-w;ports.append((e,u,c,X.get(e,0),k))
            else:
                assert e not in F;arcs.extend(((a,b,w,e,1),(b,a,1-w,e,-1)))
        # All internal arcs are already fixed. Their actual negative cycles
        # are unconditional exclusions of the supplied integer fibre.
        d,P=bellman(n,arcs)
        if P is not None:return dict(status='UNSAT',reason='fixed interior',cycle=tuple(arcs[i] for i in P))
        adj=[[] for _ in range(n)]
        for i,(a,b,w,e,k) in enumerate(arcs):adj[a].append((b,w+d[a]-d[b],i))
        A=[];W=[]
        for e,u,c,i,k in ports:
            dist={u:0};prev={};heap=[(0,u)]
            while heap:
                val,a=heappop(heap)
                if dist[a]!=val:continue
                for b,w,j in adj[a]:
                    q=val+w
                    if b not in dist or q<dist[b]:dist[b]=q;prev[b]=j;heappush(heap,(q,b))
            for f,b,c1,j,k1 in ports:
                if b not in dist:continue
                p=dist[b]-d[u]+d[b];w=(c+p+1-c1)//3
                # x_i <= x_j + w. x for a chord is oriented OUT of v.
                A.append((j,i,w));q=b;P=[]
                while q!=u:
                    z=prev[q];P.append(arcs[z]);q=arcs[z][0]
                path=((v,u,c,e,k),)+tuple(reversed(P))+((b,v,1-c1,f,-k1),)
                assert sum(a[2] for a in path)//3==w
                W.append(path)
        q,P=bellman(len(free)+1,A);total_constraints+=len(A)
        if P is not None:
            return dict(status='UNSAT',reason='star lattice cut',centre=v,inequalities=tuple(A[i] for i in P),walks=tuple(W[i] for i in P),fixed=fixed)
        for e,u,c,i,k in ports:
            if i:t[ch[e]]=base[ch[e]]+6*k*(q[i]-q[0])
        receipts.append((v,tuple(free),tuple(A),tuple(q)));eliminated+=len(free)
    R=difference_lift(B,t)
    if R['status']!='SAT':
        # A residual failure may be only in a fully fixed block. It cannot
        # contain an unfixed period after its block was solved exactly.
        assert R['status']=='CUT'
        assert all(e not in ch or ch[e] in fixed for u,v,w,e,k in R['cycle'])
        return dict(status='UNSAT',reason='fixed block',cycle=R['cycle'])
    R.update(period=tuple(t),eliminated=eliminated,constraints=total_constraints,blocks=len(blocks),receipts=tuple(receipts))
    if not any(B['target']):R['colors']=integrate(n,E,B['tree'],tuple(x%3 for x in R['signs']))
    return R


def verify_star_cut(B,fixed,R):
    """Replay star lattice NO with actual closed walks and cancelling integer
    normals. The proof never trusts an algorithmic 'infeasible' status."""
    if R.get('reason')!='star lattice cut':return False
    v=R['centre'];ch={e:i for i,e in enumerate(B['chords'])};base=list(crt_base(B))
    for i,t in fixed.items():base[i]=t
    a=offset(B,base);rho=B['rho'];normal={};bound=0
    for W in R['walks']:
        if not W or not all(x[1]==y[0] for x,y in zip(W,W[1:]+W[:1])):return False
        coeff={};const=0
        for u,w,c,e,k in W:
            if not 0<=e<len(B['edges']) or k not in (-1,1):return False
            if (u,w)!=(B['edges'][e] if k==1 else B['edges'][e][::-1]):return False
            p,q=B['edges'][e];const+=(1-k*(a[e]+rho[q]-rho[p]))//2
            if e in ch and ch[e] not in fixed:coeff[e]=coeff.get(e,0)+k
        # The valid inequality is sum coeff_e z_e <= floor(const/3).
        # This is true for every admissible sign vector, regardless of centre.
        bound+=const//3
        for e,k in coeff.items():normal[e]=normal.get(e,0)+k
    return bound<0 and not any(normal.values())


def harmonic_representatives(B,basis,reduce_basis=True):
    """Acquire rational minimum-Euclidean-norm edge lifts using the actual
    rooted graph Laplacian. Optionally LLL-reduce the lattice in this metric.
    Exact capacity replay, not LLL success, licenses simultaneous rounding.
    """
    from sympy import Matrix,zeros
    from math import lcm
    K=tuple(tuple(map(int,k)) for k in basis);h=len(K);n=B['n'];m=len(B['edges'])
    if not h:return K,()
    I=[i for i in range(n) if B['roots'][i]!=i];pos={v:i for i,v in enumerate(I)};D=zeros(m,len(I))
    for i,(u,v) in enumerate(B['edges']):
        if u in pos:D[i,pos[u]]=-1
        if v in pos:D[i,pos[v]]=1
    A=Matrix(m,h,lambda i,j:offset(B,K[j])[i]);V=A-D*(D.T*D).inv()*D.T*A if I else A
    U=tuple(tuple(Q(V[i,j]) for i in range(m)) for j in range(h))
    assert all(periods(B,u)==k for u,k in zip(U,K))
    if reduce_basis and h>1:
        den=lcm(*(v.denominator for u in U for v in u));Z=Matrix(h,m,lambda i,j:int(den*U[i][j]))
        try:
            L,T=Z.lll_transform();assert abs(int(T.det()))==1 and T*Z==L
            K1=tuple(tuple(sum(int(T[i,j])*K[j][k] for j in range(h)) for k in range(len(K[0]))) for i in range(h));U1=tuple(tuple(Q(int(L[i,j]),den) for j in range(m)) for i in range(h))
            # Euclidean LLL is just a proposal; protect the actual edge budget.
            load=lambda V:max((sum(abs(u[j]) for u in V) for j in range(m)),default=0)
            if load(U1)<load(U):K,U=K1,U1
        except (ValueError,AssertionError,ZeroDivisionError):pass
    assert all(periods(B,u)==k for u,k in zip(U,K))
    return K,U


def integer_chart(B,equations=()):
    """Full CRT lattice intersected with the square equations and additional
    actual integer period equalities. Works with dependent/empty rows.
    """
    from math import lcm
    from sympy import ZZ
    from sympy.polys.matrices import DomainMatrix
    from sympy.polys.matrices.normalforms import smith_normal_decomp
    r=len(B['target']);base=crt_base(B);A=[];b=[]
    eq=[(w,0) for w in B['square_rows'].values()]+list(equations)
    for row,c in eq:
        if len(row)!=r:raise ValueError('row carrier')
        w=tuple(map(Q,row));c=Q(c);d=lcm(c.denominator,*(x.denominator for x in w));w=tuple(int(d*x) for x in w);z=int(d*c)-dot(w,base)
        if z%6:return None
        if not any(w):
            if z:return None
            continue
        A.append(w);b.append(z//6)
    if not A:return base,tuple(tuple(6*int(i==j) for i in range(r)) for j in range(r))
    M=DomainMatrix([[ZZ(x) for x in row] for row in A],(len(A),r),ZZ);D,U,V=smith_normal_decomp(M);assert D==U*M*V
    d,u,v=D.to_list(),U.to_list(),V.to_list();c=[dot(row,b) for row in u];y=[0]*r;k=0
    for i in range(min(len(A),r)):
        a=int(d[i][i])
        if not a:break
        if c[i]%a:return None
        y[i]=int(c[i]//a);k+=1
    if any(c[k:]):return None
    t=tuple(base[i]+6*dot(v[i],y) for i in range(r));K=tuple(tuple(6*int(v[i][j]) for i in range(r)) for j in range(k,r))
    assert all(dot(row,t)==z for row,z in eq)
    assert all(dot(row,a)==0 for row,_ in eq for a in K)
    return t,K


def actual_cycles(B,horton=True):
    """Actual simple directed cycles from the supplied forest, and optionally
    every shortest-path tree. Shortest nonzero cycle in ANY linear quotient
    occurs among these candidates (not all cycles are enumerated).
    Return (chord normal, signed edge incidence, length).
    """
    from collections import deque
    E=B['edges'];n=B['n'];adj=[[] for _ in range(n)];A=set()
    for e,(u,v) in enumerate(E):adj[u].append((v,e,1));adj[v].append((u,e,-1))
    def add(P,u,v,e):
        c={e:1}
        for j,k in P[u]:c[j]=c.get(j,0)+k
        for j,k in P[v]:c[j]=c.get(j,0)-k
        W=tuple(sorted((i,k) for i,k in c.items() if k))
        if not W:return
        assert all(abs(k)==1 for i,k in W)
        if W[0][1]<0:W=tuple((i,-k) for i,k in W)
        A.add(W)
    def treepaths(roots,edges=None):
        P={u:() for u in roots};Q=deque(roots)
        while Q:
            u=Q.popleft()
            for v,e,k in adj[u]:
                if v not in P and (edges is None or e in edges):P[v]=P[u]+((e,k),);Q.append(v)
        return P
    P=treepaths(set(B['roots']),set(B['tree']))
    for e,(u,v) in enumerate(E):add(P,u,v,e)
    if horton:
        for s in range(n):
            P=treepaths((s,))
            for e,(u,v) in enumerate(E):
                if u in P:add(P,u,v,e)
    C=[]
    for W in A:
        v=dict(W);C.append((tuple(v.get(e,0) for e in B['chords']),W,len(W)))
    return tuple(sorted(C,key=lambda x:(x[2],x[0],x[1])))


def thin_periods(B,cycles=None,equations=(),orient_one=False):
    """Acquire all singleton lattice intervals for the supplied actual cycles.
    Each strict equation lowers rank. No period enumeration. Optional ONE
    globally symmetric sign choice, only in the ordinary homogeneous source.
    """
    from math import gcd
    C=actual_cycles(B) if cycles is None else tuple(cycles);eq=list(equations);r=len(B['target']);forced=[];pin=None;history=[]
    # Check every cycle receipt is a true integer circulation with correct row
    # and bound. This also admits actual integral circulation combinations.
    for w,W,L in C:
        balance=[0]*B['n'];D={}
        for e,k in W:
            if not 0<=e<len(B['edges']) or type(k) is not int:raise ValueError('circulation carrier')
            u,v=B['edges'][e];balance[u]-=k;balance[v]+=k;D[e]=D.get(e,0)+k
        if len(D)!=len(W) or any(not k for k in D.values()) or any(balance) or tuple(D.get(e,0) for e in B['chords'])!=w or sum(abs(k) for k in D.values())!=L:raise ValueError('cycle receipt')
    if orient_one and (any(B['target']) or any(z for _,z in eq)):raise ValueError('symmetry not admitted')
    while True:
        R=integer_chart(B,eq)
        if R is None:return dict(status='UNSAT',reason='integer chart',equations=tuple(eq),forced=tuple(forced),symmetry=pin)
        t,K=R;history.append(len(K));new=None;choice=None;intervals=[]
        for w,W,L in C:
            b=dot(w,t);g=gcd(*(dot(w,k) for k in K))
            if not g:
                if abs(b)>L:return dict(status='UNSAT',reason='fixed interval',cycle=(w,W,L),value=b,base=t,basis=K,equations=tuple(eq),symmetry=pin)
                lo=hi=b
            else:
                lo=b+g*((-L-b+g-1)//g);hi=b+g*((L-b)//g)
                if lo>hi:return dict(status='UNSAT',reason='empty lattice interval',cycle=(w,W,L),base=t,basis=K,step=g,equations=tuple(eq),symmetry=pin)
                if lo==hi:new=(w,lo);forced.append((w,W,L,b,g,lo));break
                if choice is None and lo==-hi and hi-lo==g and hi>0:choice=(w,hi)
            intervals.append((w,W,L,lo,hi,g))
        if new is not None:eq.append(new);continue
        if orient_one and pin is None and choice is not None:
            assert not any(b for _,b in eq);pin=choice;eq.append(choice);continue
        fixed={i:t[i] for i in range(r) if all(k[i]==0 for k in K)}
        # Tight extreme intervals force actual aligned signs on every edge
        # of the circulation, even for a long cycle. Not just triangle syntax.
        pins=[];same=[]
        for w,W,L,lo,hi,g in intervals:
            if not L:continue
            if lo==hi and abs(lo)==L:
                pins.extend((e,(1 if k*lo>0 else -1)) for e,k in W if k)
            elif lo==-L and hi==L and g==2*L:
                e,k=next((e,k) for e,k in W if k)
                same.extend((e,f,1 if k*a>0 else -1) for f,a in W if a)
        return dict(status='CHART',base=t,basis=K,rank=len(K),fixed=fixed,forced=tuple(forced),equations=tuple(eq),symmetry=pin,history=tuple(history),pins=tuple(pins),equalities=tuple(same),intervals=tuple(intervals))


def projected_integer_rank(B,basis,centres):
    """Rank of projection of the period lattice onto cycles avoiding one
    centre in each biconnected block. Return exact residual cycle normals.
    This is independent of original spanning forest choice.
    centres: one vertex per actual block, in NetworkX block order.
    """
    import networkx as nx
    from sympy import Matrix
    G=nx.Graph();G.add_nodes_from(range(B['n']));G.add_edges_from(B['edges']);blocks=list(nx.biconnected_component_edges(G));C=[];pos={B['edges'][e]:i for i,e in enumerate(B['chords'])}
    if len(centres)!=len(blocks):raise ValueError('one centre per block')
    for edges,v in zip(blocks,centres):
        H=nx.Graph();H.add_edges_from(edges)
        if v not in H:raise ValueError('centre')
        H.remove_node(v)
        for W in nx.cycle_basis(H):
            row=[0]*len(B['target'])
            for a,b in zip(W,W[1:]+W[:1]):
                j=pos.get((min(a,b),max(a,b)))
                if j is not None:row[j]+=1 if a<b else -1
            C.append(tuple(row))
    M=Matrix(len(C),len(basis),lambda i,j:dot(C[i],basis[j]))
    return M.rank(),tuple(C)


def sign_constraints(B,T):
    """Append actual extremal-cycle pins/equalities to the ternary sign source.
    Exact for the original source up to the admitted symmetry choice. Extra
    non-extremal integer equations are intentionally NOT asserted as mod3.
    """
    C=[tuple(a%3 for a in v) for v in B['columns']];b=list(B['target']);m=len(C)
    def row(entries,t):
        nonlocal C
        a=[0]*m
        for i,k in entries:a[i]=(a[i]+k)%3
        C=[v+(a[j],) for j,v in enumerate(C)];b.append(t%3)
    for i,a in T['pins']:row(((i,1),),a)
    for i,j,a in T['equalities']:row(((i,1),(j,-a)),0)
    return tuple(C),tuple(b)


def rebase_stars(B,centres):
    """Actual spanning forest with nonstar fundamental cycles forming a
    basis of all cycles avoiding the selected vertex of each block.
    Arbitrary gain target transported from the old chord offset cochain.
    """
    import networkx as nx
    from color_winding import square_space
    n=B['n'];E=B['edges'];G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(E);index={e:i for i,e in enumerate(E)};blocks=list(nx.biconnected_component_edges(G));T=set();star=set()
    if len(centres)!=len(blocks):raise ValueError('centre carrier')
    for edges,v in zip(blocks,centres):
        H=nx.Graph();H.add_edges_from(edges)
        if v not in H:raise ValueError('centre')
        N=tuple(H.neighbors(v));H.remove_node(v)
        for a,b in nx.minimum_spanning_edges(H,data=False):T.add(index[min(a,b),max(a,b)])
        for S in nx.connected_components(H):
            u=min(x for x in N if x in S);T.add(index[min(u,v),max(u,v)])
        star.update(index[min(u,v),max(u,v)] for u in N if index[min(u,v),max(u,v)] not in T)
    N=tuple(e for e in range(len(E)) if e not in T);r=len(N);adj=[[] for _ in range(n)]
    for e in T:
        u,v=E[e];adj[u].append((v,e,1));adj[v].append((u,e,-1))
    P={};rho={};roots={}
    for v in range(n):
        if v in P:continue
        P[v]=();rho[v]=0;roots[v]=v;W=[v]
        for u in W:
            for z,e,k in adj[u]:
                if z not in P:P[z]=P[u]+((e,k),);rho[z]=1-rho[u];roots[z]=v;W.append(z)
    C=[[0]*r for e in E]
    for i,e in enumerate(N):
        u,v=E[e];C[e][i]=1
        for f,k in P[u]:C[f][i]+=k
        for f,k in P[v]:C[f][i]-=k
    C=tuple(map(tuple,C));a=offset(B,B['target']);target=tuple(sum(a[e]*c[i] for e,c in enumerate(C))%3 for i in range(r));length=tuple(sum(abs(c[i]) for c in C) for i in range(r));T=tuple(sorted(T));R,count=square_space(n,E,T,target);free=tuple(i for i in range(r) if i not in R)
    return dict(n=n,edges=E,tree=T,chords=N,columns=C,target=target,length=length,rho=tuple(rho[i] for i in range(n)),roots=tuple(roots[i] for i in range(n)),square_rows=R,squares=count,homology=len(free),free=free,star=tuple(i for i,e in enumerate(N) if e in star),nonstar=tuple(i for i,e in enumerate(N) if e not in star))


def solve_rank_zero_stars(B,centres):
    """Complete, non-enumerative decision when all nonstar periods are
    forced by the full square CRT lattice (projected rank zero)."""
    H=rebase_stars(B,centres);R=integer_chart(H)
    if R is None:return dict(status='UNSAT',reason='square lattice')
    t,K=R;F=H['nonstar'];rank=sum(1 for i in F if any(v[i] for v in K))
    if rank:return dict(status='UNRESOLVED',reason='positive projected rank',nonconstant_coordinates=rank)
    L=star_complete(H,{i:t[i] for i in F});L.update(square_rank=len(K),remaining_integer_rank=0,star_variables=len(H['star']))
    return L
