"""Exact ordered colouring receivers and OpenGoat UniformTemplate compiler.

No universal small width or P=NP claim. The template uses the exact rule
semantics of PEqualNP/Defs/UniformTemplate.lean. A false result outside its
promise need not mean non-colourable; solve() has no such promise.
"""
from itertools import combinations, permutations

PERMS = tuple(permutations(range(3)))


def graph(n, edges):
    if type(n) is not int or n < 0:
        raise ValueError('vertex count')
    a = [0] * n
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError('loop or endpoint')
        a[u] |= 1 << v
        a[v] |= 1 << u
    return tuple(a)


def pair_mask(a):
    return sum(1 << (v * (v-1)//2 + u) for v in range(len(a))
               for u in range(v) if a[u] >> v & 1)


def from_mask(n, m):
    return graph(n, [(u,v) for v in range(n) for u in range(v)
                     if m >> (v*(v-1)//2+u) & 1])


def valid(a, c):
    return len(c) == len(a) and all(x in (0,1,2) for x in c) and all(
        c[u] != c[v] for u in range(len(a)) for v in range(u) if a[u] >> v & 1)


def two_list(a, t, U):
    """Exact suffix feasibility with 1 or 2 permitted colours per vertex."""
    n=len(a); L=[]
    for u in range(t,n):
        C=[c for c in range(3) if not (U[c] >> u & 1)]
        if not C: return None
        if len(C)>2: raise ValueError('not a two-list suffix')
        L.append((C[0],C[-1]))
    N=2*len(L); adj=[[] for _ in range(N)]; rev=[[] for _ in range(N)]
    def arc(i,j): adj[i].append(j);rev[j].append(i)
    for i in range(len(L)):
        for j in range(i):
            if a[t+i] >> (t+j) & 1:
                for x in (0,1):
                    for y in (0,1):
                        if L[i][x]==L[j][y]:
                            arc(2*i+x,2*j+1-y);arc(2*j+y,2*i+1-x)
    seen=set();order=[]
    for root in range(N):
        if root in seen:continue
        seen.add(root);stack=[(root,0)]
        while stack:
            u,i=stack[-1]
            if i==len(adj[u]):stack.pop();order.append(u);continue
            v=adj[u][i];stack[-1]=(u,i+1)
            if v not in seen:seen.add(v);stack.append((v,0))
    comp=[-1]*N;k=0
    for root in reversed(order):
        if comp[root]>=0:continue
        comp[root]=k;stack=[root]
        while stack:
            for v in rev[stack.pop()]:
                if comp[v]<0:comp[v]=k;stack.append(v)
        k+=1
    if any(comp[2*i]==comp[2*i+1] for i in range(len(L))):return None
    x=tuple(L[i][int(comp[2*i+1]>comp[2*i])] for i in range(len(L)))
    assert all(not (U[c]>>(t+i)&1) for i,c in enumerate(x))
    assert all(x[i]!=x[j] for i in range(len(x)) for j in range(i) if a[t+i]>>(t+j)&1)
    return x


def step(a,t,U,c):
    if U[c] >> t & 1:return None
    F=((1<<len(a))-1)^((1<<(t+1))-1)
    return tuple((u|(a[t] if i==c else 0))&F for i,u in enumerate(U))


def canonical(U,word):
    p=tuple(sorted(range(3),key=lambda i:(U[i],i)))
    return tuple(U[i] for i in p),tuple(p.index(c) for c in word)


def dominates(A,B):
    return any(all(not (A[i]&~B[p[i]]) for i in range(3)) for p in PERMS)


def solve(a,cap=None,prune=True,finish=True):
    """Unrestricted exact decision with actual lifts, or UNRESOLVED on cap.

    Pruning is decision-only, not a count-preserving transformation.
    """
    n=len(a);D={(0,0,0):()};full=(1<<n)-1;peak=raw_peak=1;removed=0
    def result(status,**kw):return dict(status=status,peak=peak,raw_peak=raw_peak,dominated=removed,**kw)
    if cap is not None and cap<1:return result('UNRESOLVED')
    for t in range(n+1):
        F=full^((1<<t)-1)
        if not D:return result('UNSAT',stop=t)
        if t==n:return result('SAT',witness=next(iter(D.values())),stop=t)
        if finish and (next(iter(D))[0]|next(iter(D))[1]|next(iter(D))[2])==F:
            # Union of the three masks is N(prefix) in the suffix, independent of colouring.
            for U,w in D.items():
                suffix=two_list(a,t,U)
                if suffix is not None:
                    c=w+suffix;assert valid(a,c);return result('SAT',witness=c,stop=t)
            return result('UNSAT',stop=t)
        N={}
        for U,w in D.items():
            for c in range(3):
                V=step(a,t,U,c)
                if V is None:continue
                if V[0]&V[1]&V[2]:continue
                V,z=canonical(V,w+(c,));N.setdefault(V,z)
                raw_peak=max(raw_peak,len(N))
                if cap is not None and len(N)>cap:return result('UNRESOLVED',stop=t)
        if prune:
            keep={}
            for V in sorted(N,key=lambda U:(sum(u.bit_count() for u in U),U)):
                if any(dominates(W,V) for W in keep):removed+=1
                else:keep[V]=N[V]
            N=keep
        D=N;peak=max(peak,len(D))
    raise AssertionError('unreachable')


def representatives(a,t,b):
    """All unions with <= b actual prefix representatives (including empty)."""
    F=((1<<len(a))-1)^((1<<t)-1)
    rows=tuple(set(a[i]&F for i in range(t))-{0});U={0};Q={0}
    for _ in range(b):
        Q={x|v for x in Q for v in rows}-U
        if not Q:break
        U|=Q
    return U


def bounded_reference(a,b,finish=True):
    """Exact acceptance property of the generated template; not unrestricted SAT."""
    n=len(a);D={(0,0,0)};full=(1<<n)-1
    if n==0:return True
    for t in range(n):
        F=full^((1<<t)-1)
        if t==n-1:return any(any(not (u>>t&1) for u in U) for U in D)
        if finish and D and (lambda U:U[0]|U[1]|U[2])(next(iter(D)))==F:
            if any(two_list(a,t,U) is not None for U in D):return True
        S=representatives(a,t+1,b);N=set()
        for U in D:
            for c in range(3):
                V=step(a,t,U,c)
                if V is not None and all(u in S for u in V):N.add(V)
        D=N
        if not D:return False
    return False


class Rules:
    """One-based public rule list with forward PREV labels and DAG sharing."""
    def __init__(self,r):self.r=r;self.L=[];self.cache={};self.labels={}
    def add(self,op,*a,force=False):
        q=(op,*a)
        if not force and q in self.cache:return self.cache[q]
        self.L.append(q);j=len(self.L);self.cache[q]=j;return j
    def E(self,a,b):return self.add('E',a,b)
    def eq(self,a,b):return self.add('eq',a,b)
    def lt(self,a,b):return self.add('lt',a,b)
    def neg(self,a):return self.add('not',a)
    def true(self):return self.eq(1,1)
    def false(self):return self.neg(self.true())
    def conjunction(self,*a):
        if not a:return self.true()
        x=a[0]
        for y in a[1:]:x=self.add('and',x,y)
        return x
    def disjunction(self,*a):
        if not a:return self.false()
        x=a[0]
        for y in a[1:]:x=self.add('or',x,y)
        return x
    def ex(self,a,x):return self.add('ex',a,x)
    def exists(self,A,x):
        for a in reversed(tuple(A)):x=self.ex(a,x)
        return x
    def forall(self,a,x):return self.neg(self.ex(a,self.neg(x)))
    def iff(self,x,y):return self.disjunction(self.conjunction(x,y),self.conjunction(self.neg(x),self.neg(y)))
    def implies(self,x,y):return self.disjunction(self.neg(x),y)
    def prev(self,label):return self.add('prev',label)
    def copy(self,x,A,B):
        # Bind distinct canonical slots A, leaving disjoint argument slots B free.
        assert len(A)==len(B) and len(set(A))==len(A) and not set(A)&set(B)
        return self.exists(A,self.conjunction(x,*(self.eq(a,b) for a,b in zip(A,B))))
    def finish(self,answer):
        self.add('and',answer,answer,force=True)
        L=tuple((op,self.labels[a[0]]) if op=='prev' else (op,*a) for op,*a in self.L)
        assert wellformed(self.r,L)
        return self.r,L


def compile_template(b,finish=True):
    """For b>=1 return a fixed ordered UniformTemplate; see theorem OG.02."""
    if type(b) is not int or b<1:raise ValueError('positive representative budget')
    h=3*b+1;r=2*h+1;R=Rules(r);t=1;p=h+1;y=r
    new=[tuple(range(2+c*b,2+(c+1)*b)) for c in range(3)]
    old=[tuple(v+h for v in L) for L in new]
    canon=tuple(range(1,h+1));oldslots=tuple(range(h+1,2*h+1))
    def U(L,cut,v):return R.disjunction(*(R.conjunction(R.lt(a,cut),R.E(a,v)) for a in L))
    base=R.conjunction(R.neg(R.ex(y,R.lt(y,t))),*(R.eq(a,t) for L in new for a in L))
    read=R.copy(R.prev('state'),canon,oldslots)
    successor=R.conjunction(R.lt(p,t),R.neg(R.ex(y,R.conjunction(R.lt(p,y),R.lt(y,t)))))
    admissible=R.conjunction(*(R.neg(R.lt(t,a)) for L in new for a in L))
    choices=[]
    for c in range(3):
        conditions=[R.neg(U(old[c],p,p))]
        for j in range(3):
            x=U(old[j],p,y)
            if j==c:x=R.disjunction(x,R.E(p,y))
            conditions.append(R.forall(y,R.implies(R.neg(R.lt(y,t)),R.iff(U(new[j],t,y),x))))
        choices.append(R.conjunction(*conditions))
    update=R.exists(oldslots,R.conjunction(read,successor,admissible,R.disjunction(*choices)))
    state=R.disjunction(base,update);R.labels['state']=state
    last=R.conjunction(state,R.neg(R.ex(y,R.lt(t,y))),R.disjunction(*(R.neg(U(L,t,t)) for L in new)))
    answer=last
    if finish:
        u,v,w=h+1,h+2,h+3
        def suffix(j):return R.neg(R.lt(j,t))
        def allow(c,j):return R.neg(U(new[c],t,j))
        def pick(a,c,j):
            others=range(c) if a==0 else range(c+1,3)
            return R.conjunction(allow(c,j),*(R.neg(allow(d,j)) for d in others))
        def lab(a,b):return ('reach',a,b)
        for a in (0,1):
            for b1 in (0,1):
                edge=R.conjunction(suffix(u),suffix(v),R.E(u,v),R.disjunction(*(
                    R.conjunction(pick(a,c,u),pick(1-b1,c,v)) for c in range(3))))
                identity=R.conjunction(suffix(u),R.eq(u,v)) if a==b1 else R.false()
                joins=[]
                for c in (0,1):
                    left=R.copy(R.prev(lab(a,c)),(v,),(w,))
                    right=R.copy(R.prev(lab(c,b1)),(u,),(w,))
                    joins.append(R.ex(w,R.conjunction(left,right)))
                j=R.disjunction(edge,identity,R.prev(lab(a,b1)),*joins)
                R.labels[lab(a,b1)]=j
        good=R.forall(u,R.implies(suffix(u),R.conjunction(
            R.disjunction(*(allow(c,u) for c in range(3))),
            R.neg(R.conjunction(*(allow(c,u) for c in range(3)))))))
        bad=R.exists((u,v),R.conjunction(R.eq(u,v),R.labels[lab(0,1)],R.labels[lab(1,0)]))
        answer=R.disjunction(last,R.conjunction(state,good,R.neg(bad)))
    return R.finish(R.exists(canon,answer))


def wellformed(r,L):
    if not L:return False
    for j,(op,*a) in enumerate(L):
        if op in ('E','eq','lt'):ok=len(a)==2 and all(1<=v<=r for v in a)
        elif op in ('and','or'):ok=len(a)==2 and all(1<=v<=j for v in a)
        elif op=='not':ok=len(a)==1 and 1<=a[0]<=j
        elif op=='ex':ok=len(a)==2 and 1<=a[0]<=r and 1<=a[1]<=j
        elif op=='prev':ok=len(a)==1 and 1<=a[0]<=len(L)
        else:ok=False
        if not ok:return False
    return True


def run_template(n,m,r,L,max_bits=1<<22):
    """Independent packed evaluator of the upstream's exact Nat-mask semantics.

    Early fixed-point exit is exact for its fixed clock. Resource cap refuses.
    """
    if n<1 or not wellformed(r,L):raise ValueError('nonempty ordered input')
    N=n**r
    if N>max_bits:raise RuntimeError('tuple budget exhausted')
    full=(1<<N)-1;axis=[]
    for a in range(r):
        stride=n**a;period=n*stride;rep=(1<<stride)-1;size=period
        # Repeat digit-0 blocks using doubling rather than a huge division.
        count=N//period;acc=0;offset=0
        while count:
            if count&1:acc|=rep<<offset;offset+=size
            count>>=1
            if count:rep|=rep<<size;size*=2
        axis.append(tuple(acc<<(d*stride) for d in range(n)))
    atoms={};adj=from_mask(n,m)
    for j,(op,*a) in enumerate(L):
        if op in ('E','eq','lt'):
            i,k=(x-1 for x in a);z=0
            for u in range(n):
                for v in range(n):
                    ok=(adj[u]>>v&1) if op=='E' else u==v if op=='eq' else u<v
                    if ok:z|=axis[i][u]&axis[k][v]
            atoms[j]=z
    prv=[0]*len(L)
    for round_id in range(1,len(L)*N+1):
        cur=[]
        for j,(op,*a) in enumerate(L):
            if j in atoms:x=atoms[j]
            elif op=='and':x=cur[a[0]-1]&cur[a[1]-1]
            elif op=='or':x=cur[a[0]-1]|cur[a[1]-1]
            elif op=='not':x=full^cur[a[0]-1]
            elif op=='prev':x=prv[a[0]-1]
            else:
                v,i=a;stride=n**(v-1);q=cur[i-1];z=0
                for d,M in enumerate(axis[v-1]):z|=(q&M)>>(d*stride)
                x=0
                for d in range(n):x|=z<<(d*stride)
            cur.append(x)
        if cur==prv:return cur[-1]==full,round_id
        prv=cur
    return prv[-1]==full,len(L)*N


def lean_rules(L):
    """Public Rule constructors, not a checked Lean theorem."""
    return '['+', '.join('.'+op+' '+' '.join(map(str,a)) for op,*a in L)+']'
