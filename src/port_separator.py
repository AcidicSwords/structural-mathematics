"""Exact finite-field separator on a supplied tree of shared linear ports.

A leaf receives the values of all rho linear functionals on its port columns.
Its callback returns None (forbidden) or a scalar contribution in F_p.
Tables count assignments to the represented subspace, not ambient assignments.
No full factor domain or tensor lift is materialized by the producer.
"""
from dataclasses import dataclass
from itertools import product
from math import isqrt
from operator import index


def dot(a,b,p):
    return sum(x*y for x,y in zip(a,b)) % p


class Frame:
    def __init__(self, vectors, n, p):
        self.n,self.p=n,p
        self.rows=[]; self.piv=[]
        for row in vectors:
            v=list(row)
            if len(v)!=n: raise ValueError('port dimension')
            v=[index(x)%p for x in v]
            for i,r in zip(self.piv,self.rows):
                a=v[i]
                if a: v=[(x-a*y)%p for x,y in zip(v,r)]
            if any(v):
                i=next(i for i,x in enumerate(v) if x)
                a=pow(v[i],-1,p)
                self.piv.append(i); self.rows.append(tuple(a*x%p for x in v))

    def coords(self,v):
        v=[index(x)%self.p for x in v]; c=[]
        if len(v)!=self.n: raise ValueError('vector dimension')
        for i,r in zip(self.piv,self.rows):
            a=v[i];c.append(a)
            if a:v=[(x-a*y)%self.p for x,y in zip(v,r)]
        if any(v):raise ValueError('vector outside span')
        return tuple(c)

    def extend(self,values):
        if len(values)!=len(self.rows):raise ValueError('functional arity')
        x=[0]*self.n
        for i,r,y in reversed(list(zip(self.piv,self.rows,values))):
            x[i]=(y-dot(r,x,self.p))%self.p
        return tuple(x)

    def perp(self):
        rows=[]
        for j in range(self.n):
            if j in self.piv:continue
            x=[0]*self.n;x[j]=1
            for i,r in reversed(list(zip(self.piv,self.rows))):x[i]=-dot(r,x,self.p)%self.p
            rows.append(tuple(x))
        return Frame(rows,self.n,self.p)

    def plus(self,B):return Frame(self.rows+B.rows,self.n,self.p)
    def meet(self,B):return self.perp().plus(B.perp()).perp()

    def restriction(self,B):return tuple(self.coords(v) for v in B.rows)


def restrict(values,coeffs,p):
    return tuple(tuple(dot(v,c,p) for c in coeffs) for v in values)


@dataclass
class Node:
    span: Frame
    leaf: int | None = None
    left: object = None
    right: object = None
    boundary: Frame | None = None
    table: dict | None = None


def balanced(ids):
    if len(ids)==1:return ids[0]
    j=len(ids)//2
    return (balanced(ids[:j]),balanced(ids[j:]))


def solve(ports, tests, n, rho, p, tree=None, limit=None):
    """Return exact ambient counts by total residue, witnesses, and cost metrics.

    ports[j] is a sequence of length-n column vectors. tests[j] accepts
    a rho-by-width tuple of evaluations. Each leaf occurs exactly once.
    A cap limits enumerated leaf assignments + compatible joins, and raises.
    The caller must supply actual fixed, deterministic local functions.
    """
    if p<2 or any(p%q==0 for q in range(2,isqrt(p)+1)) or n<0 or rho<1:
        raise ValueError('finite field and positive factor width required')
    if len(ports)!=len(tests) or not ports:raise ValueError('nonempty aligned leaves required')
    ports=[tuple(tuple(index(x)%p for x in v) for v in P) for P in ports]
    if any(len(v)!=n for P in ports for v in P):raise ValueError('port dimension')
    seen=[]
    def build(t):
        if isinstance(t,int):
            if not 0<=t<len(ports):raise ValueError('leaf index')
            seen.append(t);return Node(Frame(ports[t],n,p),t)
        if not isinstance(t,(tuple,list)) or len(t)!=2:raise ValueError('binary tree')
        A,B=map(build,t);return Node(A.span.plus(B.span),None,A,B)
    root=build(tree if tree is not None else balanced(list(range(len(ports)))))
    if sorted(seen)!=list(range(len(ports))):raise ValueError('leaf coverage')
    stats=dict(leaf_evaluations=0,compatible_joins=0,max_boundary=0,max_join_dimension=0,max_table=0,root_rank=len(root.span.rows))
    def tick(key):
        if limit is not None and stats['leaf_evaluations']+stats['compatible_joins']>=limit:
            raise RuntimeError('port separator budget exhausted; unresolved')
        stats[key]+=1
    def put(table,key,count,ptr):
        old=table.get(key)
        table[key]=(count+(old[0] if old else 0),old[1] if old else ptr)
    def visit(N,ext):
        N.boundary=N.span.meet(ext);I=N.boundary
        stats['max_boundary']=max(stats['max_boundary'],len(I.rows));table={}
        if N.leaf is not None:
            r=len(N.span.rows);pc=tuple(N.span.coords(v) for v in ports[N.leaf]);bc=N.span.restriction(I)
            for a in product(range(p),repeat=r*rho):
                tick('leaf_evaluations');vals=tuple(a[j*r:(j+1)*r] for j in range(rho))
                s=tests[N.leaf](restrict(vals,pc,p))
                if s is not None:put(table,(restrict(vals,bc,p),index(s)%p),1,vals)
        else:
            A,B=N.left,N.right
            visit(A,ext.plus(B.span));visit(B,ext.plus(A.span))
            IA,IB=A.boundary,B.boundary;J=A.span.meet(B.span)
            ac=IA.restriction(J);bc=IB.restriction(J)
            # Build coordinates in concatenated child boundary bases, retaining
            # a linear section from their sum into the concatenated list.
            cols=IA.rows+IB.rows;r=len(cols)
            augmented=Frame([tuple(v)+tuple(int(i==j) for j in range(r)) for i,v in enumerate(cols)],n+r,p)
            # The nonzero ambient projections of the echelon rows form a basis.
            nonzero=[row for row in augmented.rows if any(row[:n])]
            C=Frame([row[:n] for row in nonzero],n,p)
            assert C.rows==[row[:n] for row in nonzero]
            pc=[]
            for v in I.rows:
                u=C.coords(v)
                pc.append(tuple(sum(a*row[n+j] for a,row in zip(u,nonzero))%p for j in range(r)))
            stats['max_join_dimension']=max(stats['max_join_dimension'],len(C.rows))
            bucket={}
            for key,(count,_) in B.table.items():bucket.setdefault(restrict(key[0],bc,p),[]).append((key,count))
            for ka,(ca,_) in A.table.items():
                for kb,cb in bucket.get(restrict(ka[0],ac,p),()):
                    tick('compatible_joins')
                    vals=tuple(a+b for a,b in zip(ka[0],kb[0]))
                    key=(restrict(vals,pc,p),(ka[1]+kb[1])%p)
                    put(table,key,ca*cb,(ka,kb))
        N.table=table;stats['max_table']=max(stats['max_table'],len(table))
    visit(root,Frame([],n,p))
    def witness(key):
        eqs=[];values=[]
        def walk(N,key):
            ptr=N.table[key][1]
            if N.leaf is not None:
                eqs.extend(N.span.rows);values.extend(zip(*ptr));return
            walk(N.left,ptr[0]);walk(N.right,ptr[1])
        walk(root,key)
        # Solve all leaf equations together. Independent original equations
        # suffice; check the remaining equations against the returned witness.
        R=Frame(eqs,n,p)
        # Echelon row operations on equations and right hand sides together.
        F=Frame([tuple(row)+tuple(y) for row,y in zip(eqs,values)],n+rho,p)
        if any(not any(row[:n]) and any(row[n:]) for row in F.rows):raise AssertionError('incompatible receipt')
        H=[row for row in F.rows if any(row[:n])]
        assert R.rows==[row[:n] for row in H]
        Z=tuple(R.extend(tuple(row[n+j] for row in H)) for j in range(rho))
        assert all(tuple(dot(z,v,p) for z in Z)==y for v,y in zip(eqs,values))
        return Z
    factor=p**(rho*(n-len(root.span.rows)))
    counts={key[1]:c*factor for key,(c,_) in root.table.items()}
    witnesses={key[1]:witness(key) for key in root.table}
    for s,Z in witnesses.items():
        actual=[f(tuple(tuple(dot(z,v,p) for v in P) for z in Z)) for P,f in zip(ports,tests)]
        assert all(x is not None for x in actual) and sum(actual)%p==s
    return counts,witnesses,stats


def circuit_code(gates,n_inputs):
    """AG.08 sparse observation code for topologically ordered AND/NOT gates.

    Return dimension, list of functions on Boolean factors, and source edit.
    Output is the last variable; gates are ('and', i,j) or ('not', i).
    """
    if n_inputs<1:raise ValueError('positive input count')
    gates=list(gates);n=n_inputs+len(gates)
    for k,g in enumerate(gates,n_inputs):
        if g[0] not in ('and','not') or len(g)!=(3 if g[0]=='and' else 2) or any(not 0<=a<k for a in g[1:]):
            raise ValueError('invalid gate')
    def code(z):
        x,s,t=z[:n],z[n],z[n+1]
        residual=[]
        for k,g in enumerate(gates,n_inputs):
            residual.append(x[k]^(x[g[1]]&x[g[2]]) if g[0]=='and' else x[k]^x[g[1]]^s)
        residual.append(x[-1]^s)
        return (t,)+tuple((1-s)*a for a in x)+tuple(residual)
    def edit(z):return tuple(z[:-1])+(z[-1]^z[-2],)
    def decoder(q):return (int(not any(q[1:n+1])) & int(any(q[n+1:])))
    return n+2,code,edit,decoder


def semantic_separator(ports, functions, n, rho, p, tree=None, limit=None):
    """The last function is the candidate; earlier functions form the code.

    Return a pair of actual factors separating semantic dependence, or None.
    No polynomial mask, pair-domain materialization or decoder table.
    """
    if not functions:raise ValueError('candidate required')
    predicates=[]
    for i,f in enumerate(functions):
        def pred(Y,f=f,neq=(i==len(functions)-1)):
            return 0 if ((f(Y[:rho])!=f(Y[rho:]))==neq) else None
        predicates.append(pred)
    C,W,stats=solve(ports,predicates,n,2*rho,p,tree,limit)
    if not C:return None,stats
    Z=W[0]
    return (Z[:rho],Z[rho:]),stats


def learn_decoder(ports, functions, roles, h, n, rho, p, tree=None, limit=None):
    """Counterexample-guided linear decoder on a supplied local dictionary.

    Each role is a coefficient index in [0,h), or -1 for a target term.
    The candidate functions and target may be sums of many local terms.
    Returns coefficients or None, actual sample equations, and costs.
    """
    if h<0 or len(ports)!=len(functions) or len(roles)!=len(ports) or any(r not in range(-1,h) for r in roles):
        raise ValueError('dictionary roles')
    rows=[];points=[];calls=0;cost=0
    while True:
        F=Frame(rows,h+1,p)
        if any(not any(row[:h]) and row[h] for row in F.rows):
            return None,points,dict(separator_calls=calls,samples=len(points),enumerated_events=cost)
        E=Frame([row[:h] for row in F.rows],h,p)
        c=E.extend([row[h] for row in F.rows])
        weights=[-1 if r==-1 else c[r] for r in roles]
        tests=[lambda Y,f=f,w=w:w*f(Y)%p for f,w in zip(functions,weights)]
        C,W,s=solve(ports,tests,n,rho,p,tree,limit)
        calls+=1;cost+=s['leaf_evaluations']+s['compatible_joins']
        bad=next((q for q in C if q),None)
        if bad is None:return c,points,dict(separator_calls=calls,samples=len(points),enumerated_events=cost)
        Z=W[bad];row=[0]*(h+1)
        for P,f,r in zip(ports,functions,roles):
            v=f(tuple(tuple(dot(z,u,p) for u in P) for z in Z))%p
            j=h if r==-1 else r;row[j]=(row[j]+v)%p
        assert (dot(c,row[:h],p)-row[h])%p!=0
        assert len(Frame(rows+[row],h+1,p).rows)>len(F.rows)
        rows.append(tuple(row));points.append(Z)
        assert len(points)<=h+1
