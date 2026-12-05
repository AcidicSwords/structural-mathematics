"""CR.19-22: source-bound phase histories and buffered resource reconstruction.
Exact integer/rational arithmetic. No lifted phase-state enumeration in the
producer. The flow producer requires a supplied exact feasible rational flow;
it is not a general integer programming solver.
"""
from collections import deque
from copy import copy
from dataclasses import dataclass
from math import gcd, lcm, prod
from operator import index
from sympy import Matrix, Rational, diag, zeros, ceiling, floor
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp
from sympy import ZZ


def residue(v, mods):
    v = tuple(index(x) for x in v)
    if len(v) != len(mods):
        raise ValueError('phase dimension')
    return tuple(x % m for x, m in zip(v, mods))


def egcd(a, b):
    if b == 0:
        return abs(a), (1 if a >= 0 else -1), 0
    g, s, t = egcd(b, a % b)
    return g, t, s - (a // b) * t


class ResidueSubgroup:
    """Subgroup via its full-rank integer preimage lattice; retain actual tags."""
    def __init__(self, mods):
        self.mods = tuple(index(m) for m in mods)
        if not self.mods or any(m < 1 for m in self.mods):
            raise ValueError('positive moduli required')
        self.H = diag(*self.mods)
        self.I = self.H.inv()
        self.steps = []

    def contains(self, v):
        return all(x.q == 1 for x in self.I * Matrix(residue(v, self.mods)))

    @property
    def size(self):
        return prod(q for q, *_ in self.steps)

    def insert(self, v, tag=None):
        v = residue(v, self.mods)
        b = self.I * Matrix(v)
        q = lcm(*(int(x.q) for x in b))
        if q == 1:
            return False
        self.steps.append((q, self.I, v, tag))
        self.H = hermite_normal_form(self.H.row_join(Matrix(v)))
        self.I = self.H.inv()
        assert prod(self.mods) == self.size * abs(int(self.H.det()))
        return True

    def decompose(self, v):
        """Bounded nonnegative exponents in the actual generator chain."""
        v = residue(v, self.mods)
        if not self.contains(v):
            return None
        out = []
        for q, I, h, tag in reversed(self.steps):
            a, b = q * I * Matrix(v), q * I * Matrix(h)
            assert all(x.q == 1 for x in list(a) + list(b))
            g, c = q, 0
            for ai, bi in zip(a, b):
                g, s, t = egcd(g, int(bi))
                c = s*c + t*int(ai)
            assert g == 1
            c %= q
            v = residue((x-c*y for x,y in zip(v,h)), self.mods)
            assert all(x.q == 1 for x in I*Matrix(v))
            if c:
                out.append((tag, c))
        assert not any(v)
        return list(reversed(out))

    def separator(self, v):
        """A character into Z/lcm(mods) vanishing on this subgroup."""
        v = residue(v, self.mods)
        if self.contains(v):
            return None
        m = lcm(*self.mods)
        J = m*self.I
        assert all(x.q == 1 for x in J)
        for row in J.tolist():
            f = tuple(int(x) % m for x in row)
            if sum(a*b for a,b in zip(f,v)) % m:
                return m, f
        raise AssertionError('missing lattice separator')


@dataclass(frozen=True)
class Edge:
    u: int
    v: int
    phase: tuple
    duration: int = 1


class HistoryChart:
    def __init__(self, n, mods, edges, root=0):
        self.n, self.mods, self.root = index(n), tuple(mods), index(root)
        if self.n < 1 or not 0 <= self.root < self.n:
            raise ValueError('root or vertex count')
        self.H = ResidueSubgroup(self.mods)
        self.edges = tuple(Edge(index(e.u), index(e.v), residue(e.phase,self.mods), index(e.duration)) for e in edges)
        if any(not(0<=e.u<n and 0<=e.v<n) or e.duration<0 for e in self.edges):
            raise ValueError('invalid edge')
        adj = [[] for _ in range(n)]; rev = [[] for _ in range(n)]
        for i,e in enumerate(self.edges):
            adj[e.u].append((e.v,i)); rev[e.v].append((e.u,i))
        def tree(A, reverse):
            paths = {root: ()}; q = deque([root])
            while q:
                u=q.popleft()
                for v,i in A[u]:
                    if v not in paths:
                        paths[v]=(i,)+paths[u] if reverse else paths[u]+(i,)
                        q.append(v)
            if len(paths)!=n:
                raise ValueError('strong connectivity required')
            return paths
        self.P, self.Q = tree(adj,False),tree(rev,True)
        self.loops = tuple(self.P[e.u]+(i,)+self.Q[e.v] for i,e in enumerate(self.edges)) + tuple(self.P[v]+self.Q[v] for v in range(n))
        for w in sorted(self.loops,key=lambda w:(self.weight(w)[1],len(w),w)):
            self.H.insert(self.weight(w)[0],w)
        # Independent telescoping-defect coverage check.
        ps = {v:self.weight(w)[0] for v,w in self.P.items()}
        for e in self.edges:
            assert self.H.contains(tuple(a+b-c for a,b,c in zip(ps[e.u],e.phase,ps[e.v])))

    def weight(self, word):
        return (residue((sum(self.edges[i].phase[j] for i in word) for j in range(len(self.mods))),self.mods),
                sum(self.edges[i].duration for i in word))

    def base(self,s,t): return self.Q[s]+self.P[t]

    def possible(self,s,t,phase):
        b,_=self.weight(self.base(s,t))
        return self.H.contains(tuple(a-c for a,c in zip(residue(phase,self.mods),b)))

    def witness(self,s,t,phase):
        b,_=self.weight(self.base(s,t))
        loops=self.H.decompose(tuple(a-c for a,c in zip(residue(phase,self.mods),b)))
        if loops is None: return None
        return [(self.Q[s],1),*loops,(self.P[t],1)]

    def replay(self,s,t,segments):
        """Check compressed actual paths, without expanding loop repetitions."""
        v=s; phase=[0]*len(self.mods); duration=0
        for w,c in segments:
            c=index(c)
            if c<1: raise ValueError('positive repetition required')
            u=v
            for i in w:
                if not 0<=i<len(self.edges) or self.edges[i].u!=v:
                    raise ValueError('noncomposable path')
                v=self.edges[i].v
            if c>1 and u!=v: raise ValueError('repeated nonloop')
            g,d=self.weight(w)
            phase=[(a+c*b)%m for a,b,m in zip(phase,g,self.mods)]
            duration+=c*d
        if v!=t: raise ValueError('wrong endpoint')
        return tuple(phase),duration

    def duration_bound(self,s,t):
        return self.weight(self.base(s,t))[1]+sum((q-1)*self.weight(w)[1] for q,_,_,w in self.H.steps)

    def _projection(self, coordinates):
        coordinates=tuple(index(i) for i in coordinates)
        if len(set(coordinates))!=len(coordinates) or any(not 0<=i<len(self.mods) for i in coordinates):
            raise ValueError('distinct valid coordinates required')
        C=ResidueSubgroup(tuple(self.mods[i] for i in coordinates) or (1,))
        for _,_,g,w in self.H.steps:
            C.insert(tuple(g[i] for i in coordinates) or (0,),w)
        return C

    def projected(self,s,t,coordinates,values):
        """Membership for a coordinate observation; projection preserves attainability."""
        coordinates=tuple(coordinates); C=self._projection(coordinates)
        base=self.weight(self.base(s,t))[0]
        values=tuple(values)
        if len(values)!=len(coordinates): raise ValueError('observation dimension')
        delta=tuple(x-base[i] for x,i in zip(values,coordinates)) or (0,)
        return C.contains(delta),C.size

    def conditioned(self,s,t,observed,values,features):
        """Feature cardinality and two actual histories if it is ambiguous."""
        observed,features=tuple(observed),tuple(features)
        O=self._projection(observed);self._projection(features)
        values=tuple(values)
        if len(values)!=len(observed): raise ValueError('observation dimension')
        b=self.weight(self.base(s,t))[0]
        loops=O.decompose(tuple(x-b[i] for x,i in zip(values,observed)) or (0,))
        if loops is None: return 0,None,None
        w=[(self.Q[s],1),*loops,(self.P[t],1)]
        joint=tuple(dict.fromkeys(observed+features));J=self._projection(joint)
        count=J.size//O.size
        if count==1:return count,w,None
        # Lattice vectors with observed coordinates exactly zero generate
        # the kernel modulo observations: subtract observed modulus columns.
        L=self.H.H
        if observed:
            A=L[list(observed),:]
            D,U,V=(X.to_Matrix() for X in smith_normal_decomp(DomainMatrix.from_Matrix(A).convert_to(ZZ)))
            rank=sum(D[i,i]!=0 for i in range(min(D.shape)))
            K=L*V[:,rank:]
        else:K=L
        g=self.replay(s,t,w)[0]
        for j in range(K.cols):
            d=residue(K[:,j],self.mods)
            if any(d[i] for i in features):
                assert not any(d[i] for i in observed)
                w2=self.witness(s,t,tuple(a+b for a,b in zip(g,d)))
                assert w2 is not None
                return count,w,w2
        raise AssertionError('missing conditional ambiguity witness')

    def with_edge(self,edge):
        """Retain all old rooted paths; acquire just one new actual loop."""
        e=Edge(index(edge.u),index(edge.v),residue(edge.phase,self.mods),index(edge.duration))
        if not(0<=e.u<self.n and 0<=e.v<self.n) or e.duration<0: raise ValueError('invalid edge')
        C=copy(self);C.H=copy(self.H);C.H.steps=list(self.H.steps)
        C.edges=self.edges+(e,)
        w=self.P[e.u]+(len(self.edges),)+self.Q[e.v]
        C.loops=self.loops+(w,)
        C.H.insert(C.weight(w)[0],w)
        return C


class TimedHistory:
    """One exact nonnegative integer duration plus finite phase group."""
    def __init__(self, chart):
        self.chart=chart
        candidates=[]
        for w in chart.loops:
            g,t=chart.weight(w)
            if t:
                order=lcm(*(m//gcd(m,x) for m,x in zip(chart.mods,g)))
                candidates.append((t*order,w,order))
        if not candidates: raise ValueError('positive-duration closed walk required')
        self.period,self.pump,self.repeat=min(candidates)
        self.aug=HistoryChart(chart.n,(self.period,*chart.mods),[Edge(e.u,e.v,(e.duration,*e.phase),e.duration) for e in chart.edges],chart.root)
        self.min_period=lcm(*(int(x.q) for x in self.aug.H.I[:,0]))
        assert self.period%self.min_period==0

    def classify(self,s,t,phase,duration):
        """possible / impossible / unresolved; exact above duration_bound."""
        duration=index(duration)
        if duration<0: return 'impossible',None
        phase=residue(phase,self.chart.mods)
        w=self.aug.witness(s,t,(duration,*phase))
        if w is None: return 'impossible',None
        actual=self.aug.replay(s,t,w)[1]
        if actual>duration: return 'unresolved',None
        k=(duration-actual)//self.period
        assert (duration-actual)%self.period==0
        if k: w.insert(1,(self.pump,k*self.repeat))
        assert self.chart.replay(s,t,w)==(phase,duration)
        return 'possible',w

    def progression(self,s,t,phase):
        w=self.chart.witness(s,t,phase)
        if w is None: return None
        t0=self.chart.replay(s,t,w)[1]
        return t0%self.min_period,self.min_period,self.aug.duration_bound(s,t)


class FlowChart:
    """Buffered lattice rounding for exact multiple resources + modular phases.
    Each edge has cost in Z^k, phase in a finite product of residue groups.
    Incidence convention: head minus tail. Positive integral counts yield an
    Euler trail for connected support; the producer makes every edge positive.
    """
    def __init__(self,n,endpoints,costs,phases,mods):
        self.n=index(n);self.mods=tuple(index(m) for m in mods)
        self.endpoints=tuple((index(u),index(v)) for u,v in endpoints)
        self.E=len(self.endpoints);self.k=len(costs[0]) if len(costs) else 0;self.q=len(self.mods)
        if self.n<1 or not self.E or not self.k or not self.q or any(m<1 for m in self.mods): raise ValueError('invalid flow carrier')
        if len(costs)!=self.E or len(phases)!=self.E or any(len(c)!=self.k for c in costs): raise ValueError('edge label count')
        if any(not(0<=u<self.n and 0<=v<self.n) for u,v in self.endpoints): raise ValueError('endpoint')
        A=Matrix([[index(x) for x in c] for c in costs]).T
        F=Matrix([residue(g,self.mods) for g in phases]).T
        B=Matrix(self.n,self.E,lambda i,j:int(i==self.endpoints[j][1])-int(i==self.endpoints[j][0]))
        self.C=B.col_join(A);self.F=F
        D=self.C.row_join(zeros(self.n+self.k,self.q)).col_join(F.row_join(diag(*self.mods)))
        self.D=D
        S,U,W=(X.to_Matrix() for X in smith_normal_decomp(DomainMatrix.from_Matrix(D).convert_to(ZZ)))
        h=sum(S[i,i]!=0 for i in range(min(S.shape)))
        self.J=W[:,:h]*diag(*(1/S[i,i] for i in range(h)))*U[:h,:]
        assert D*self.J*D==D and all(x.q==1 for x in self.J*D)
        intervals=[(sum(min(0,x) for x in row),sum(max(0,x) for x in row)) for row in self.C.tolist()]+[(0,m-1) for m in self.mods]
        self.buffer=tuple(1+max(0,int(ceiling(-sum(min(a*lo,a*hi) for a,(lo,hi) in zip(row,intervals))))) for row in self.J[:self.E,:].tolist())
        # Actual positive circulation, no enumeration of cycles.
        graph=HistoryChart(self.n,(1,),[Edge(u,v,(0,),1) for u,v in self.endpoints])
        z=[0]*self.E
        for i,(u,v) in enumerate(self.endpoints):
            for j in graph.P[u]+(i,)+graph.Q[v]: z[j]+=self.buffer[i]
        self.shift=tuple(z)
        assert all(x>=b for x,b in zip(z,self.buffer)) and not any(self.C[:self.n,:]*Matrix(z))

    def target(self,s,t,cost,phase):
        cost=tuple(index(x) for x in cost)
        if len(cost)!=self.k or not(0<=s<self.n and 0<=t<self.n): raise ValueError('target shape')
        return Matrix([int(i==t)-int(i==s) for i in range(self.n)]+list(cost)+list(residue(phase,self.mods)))

    def lattice_member(self,y):
        v=self.J*y
        return self.D*v==y and all(x.q==1 for x in v)

    def lift(self,s,t,cost,phase,f):
        """Exact rational f is a supplied feasible flow above the buffer."""
        y=self.target(s,t,cost,phase)
        f=tuple(f)
        if any(isinstance(x,float) for x in f): raise ValueError('exact rational flow required')
        f=Matrix([Rational(x) for x in f])
        if f.shape!=(self.E,1) or self.C*f!=y[:self.n+self.k,:] or any(x<b for x,b in zip(f,self.buffer)):
            raise ValueError('missing buffered real-flow certificate')
        if not self.lattice_member(y): return None
        z=f.applyfunc(floor)
        diff=y-self.D*Matrix(list(z)+[0]*self.q)
        for i,m in enumerate(self.mods): diff[self.n+self.k+i]%=m
        correction=self.J*diff
        assert self.D*correction==diff and all(x.q==1 for x in correction)
        x=tuple(int(v) for v in z+correction[:self.E,:])
        assert all(v>=1 for v in x) and self.C*Matrix(x)==y[:self.n+self.k,:]
        assert residue(self.F*Matrix(x),self.mods)==residue(phase,self.mods)
        return x
