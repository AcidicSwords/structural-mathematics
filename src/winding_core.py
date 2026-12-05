"""OG.29-34: exact residual integer acquisition for rounded winding bodies.

The algorithm learns actual simple-cycle rows and adds only saturated spans
of independent nonprimitive tight rows to its integer core. The reference LP
backend uses floating proposals ONLY with exact rational primal/dual replay;
its cut loop and core-only branch tree are not a Lenstra implementation.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm
from sympy import Matrix, ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp
from winding_acquisition import bellman, crt_base, dot, rounded_separator, Implications
from color_winding import difference_lift


class Refusal(Exception):
    def __init__(self,message,*,calls=0,branches=0):
        super().__init__(message)
        self.calls=calls
        self.branches=branches


def exact_scalar(x):
    """The replay carrier excludes floating point, including integer-looking floats."""
    return type(x) in (int,Q)


def linear_carrier(A,b,n,integral=False):
    scalar=(lambda x:type(x) is int) if integral else exact_scalar
    return (type(n) is int and n>=0 and len(A)==len(b) and
            all(len(a)==n and all(scalar(x) for x in a) for a in A) and
            all(scalar(x) for x in b))


def mat(rows,n):
    return Matrix(len(rows),n,lambda i,j:rows[i][j])


def tuples(M):
    return tuple(tuple(int(M[i,j]) for j in range(M.cols)) for i in range(M.rows))


def snf_rows(rows,n):
    A=DomainMatrix([[ZZ(x) for x in a] for a in rows],(len(rows),n),ZZ)
    D,P,U=smith_normal_decomp(A)
    assert D==P*A*U
    D,P,U=D.to_Matrix(),P.to_Matrix(),U.to_Matrix()
    assert abs(P.det())==abs(U.det())==1
    return D,P,U


def core_chart(rows,n):
    """Saturated span of actual integer rows, in original coordinates.
    U maps new coordinates to original ones. The first d new coordinates
    are precisely a basis of the saturated dual core, not a finite-index sublattice.
    """
    rows=tuple(map(tuple,rows));A=mat(rows,n);ids=A.T.rref()[1];d=len(ids)
    if not d:return Matrix.eye(n),0
    D,P,U=snf_rows([rows[i] for i in ids],n)
    assert all(D[i,i]!=0 for i in range(d))
    assert A*U[:,d:]==Matrix.zeros(len(rows),n-d)
    assert abs(U.det())==1
    return U,d


def defect(rows,n):
    """An independent family's explicit missing generator d*v=sum c_i*a_i.
    d>1 and some c_i not divisible by d prove nonprimitivity by independence.
    Return None for a saturated independent family.
    """
    rows=tuple(map(tuple,rows));k=len(rows)
    if not k:return None
    A=mat(rows,n)
    if A.rank()!=k:raise ValueError('independent rows required')
    D,P,U=snf_rows(rows,n)
    for i in range(k):
        d=int(D[i,i]);assert d
        if abs(d)==1:continue
        c=tuple(int(P[i,j])*(1 if d>0 else -1) for j in range(k));d=abs(d)
        v=tuple(map(int,U.inv().row(i)))
        assert any(x%d for x in c)
        assert tuple(d*x for x in v)==tuple(sum(a[j]*x for a,x in zip(rows,c)) for j in range(n))
        return dict(divisor=d,coefficients=c,missing=v)
    return None


def minimal_defect(rows,n):
    """Greedily shrink an actual independent defective family. No subset search."""
    rows=tuple(map(tuple,rows));ids=list(range(len(rows)))
    if defect(rows,n) is None:return None
    for j in tuple(ids):
        I=[i for i in ids if i!=j]
        if defect([rows[i] for i in I],n) is not None:ids=I
    R=defect([rows[i] for i in ids],n)
    assert R is not None
    return tuple(ids),R


def is_signed_row(a):
    return all(x in (-1,0,1) for x in a) and sum(x!=0 for x in a)<=2


def signed_solve(rows,rhs,n):
    """Exact signed two-variable inequality feasibility (UTVPI).
    Bellman--Ford gives a half-integral model; all possible nearest integer
    roundings are represented by 2-SAT. The rounding theorem is complete.
    """
    A=tuple(map(tuple,rows));b=tuple(rhs)
    if not linear_carrier(A,b,n,integral=True) or any(not is_signed_row(a) for a in A):raise ValueError('integer signed carrier')
    arcs=[]
    def node(i,s):return 2*i+int(s<0)
    for j,(a,c) in enumerate(zip(A,b)):
        terms=[(i,s) for i,s in enumerate(a) if s]
        if not terms:
            if c<0:return dict(status='UNSAT',reason='constant',row=j)
        elif len(terms)==1:
            i,s=terms[0];u=node(i,-s);v=node(i,s);arcs.append((u,v,2*c,j))
        else:
            (i,s),(k,t)=terms;u=node(k,-t);v=node(i,s)
            arcs.extend(((u,v,c,j),(v^1,u^1,c,j)))
    p,P=bellman(2*n,arcs)
    if P is not None:return dict(status='UNSAT',reason='signed negative cycle',cycle=tuple(arcs[i] for i in P))
    h=tuple(p[2*i]-p[2*i+1] for i in range(n)) # 2*x
    assert all(dot(a,h)<=2*c for a,c in zip(A,b))
    S=Implications(n);l=tuple(x//2 for x in h);u=tuple((x+1)//2 for x in h)
    # For each actual row enumerate only the at-most-four rounding pairs.
    for j,(a,c) in enumerate(zip(A,b)):
        I=[i for i,s in enumerate(a) if s]
        for bits in product((0,1),repeat=len(I)):
            if sum(a[i]*(u[i] if q else l[i]) for i,q in zip(I,bits))<=c:continue
            # variable literal 2*i is true; forbid chosen tuple.
            neg=[2*i+q for i,q in zip(I,bits)]
            if len(neg)==1:S.clause(neg[0],neg[0])
            elif len(neg)==2:S.clause(*neg)
            else:S.failed=True
    if not S.close():return dict(status='UNSAT',reason='nearest-rounding 2SAT',half=h,implications=tuple(sorted(S.edges)))
    z=tuple(u[i] if S.model[i] else l[i] for i in range(n))
    assert all(dot(a,z)<=c for a,c in zip(A,b))
    return dict(status='POINT',point=z,half=h,rounding_clauses=len(S.edges))


def certified_lp(A,b,n,c):
    """Maximize c*x over a bounded nonempty polyhedron, or exact Farkas NO.
    Only checked rational receipts are admitted. Floating solver status is not a proof.
    """
    A=tuple(map(tuple,A));b=tuple(b);c=tuple(c);m=len(A)
    if not linear_carrier(A,b,n) or len(c)!=n or not all(exact_scalar(x) for x in c):raise ValueError('exact LP carrier')
    if not n:
        bad=next((i for i,x in enumerate(b) if x<0),None)
        return dict(status='OPT',point=(),value=Q(0),dual=(Q(0),)*m) if bad is None else dict(status='EMPTY',dual=tuple(Q(int(i==bad)) for i in range(m)))
    import numpy as np
    from scipy.optimize import linprog
    try:M=np.array(A,dtype=float).reshape((m,n));B=np.array(b,dtype=float);C=np.array(c,dtype=float)
    except (OverflowError,ValueError) as e:raise Refusal('LP coefficient outside proposal carrier') from e
    if not all(np.isfinite(x).all() for x in (M,B,C)):raise Refusal('LP coefficient outside proposal carrier')
    p=linprog(-C,A_ub=M,b_ub=B,bounds=[(None,None)]*n,method='highs-ds')
    for den in (10**3,10**6,10**9):
        if p.success:
            z=tuple(Q(float(x)).limit_denominator(den) for x in p.x)
            y=tuple(Q(float(-x)).limit_denominator(den) for x in p.ineqlin.marginals)
            if all(dot(a,z)<=d for a,d in zip(A,b)) and all(v>=0 for v in y) and all(sum(a[j]*v for a,v in zip(A,y))==c[j] for j in range(n)) and dot(c,z)==dot(y,b):
                return dict(status='OPT',point=z,value=dot(c,z),dual=y)
    # Farkas receipt independently proposed and checked, even if first call failed for another reason.
    p=linprog(B,A_eq=np.vstack([M.T,np.ones(m)]),b_eq=[0]*n+[1],bounds=[(0,None)]*m,method='highs')
    if p.success:
        for den in (10**3,10**6,10**9):
            y=tuple(Q(float(x)).limit_denominator(den) for x in p.x)
            if all(v>=0 for v in y) and all(sum(a[j]*v for a,v in zip(A,y))==0 for j in range(n)) and dot(y,b)<0:return dict(status='EMPTY',dual=y)
    raise Refusal('no exact LP receipt')


def verify_lp(A,b,c,R):
    """Reject malformed or inexact receipts before any arithmetic is trusted."""
    try:
        A=tuple(map(tuple,A));b=tuple(b);c=tuple(c);y=tuple(R['dual']);n=len(c)
        if not linear_carrier(A,b,n) or not all(exact_scalar(x) for x in c):return False
        if R['status'] not in ('EMPTY','OPT') or len(y)!=len(A) or any(not exact_scalar(x) or x<0 for x in y):return False
        v=tuple(sum(a[j]*x for a,x in zip(A,y)) for j in range(n))
        if R['status']=='EMPTY':return not any(v) and dot(y,b)<0
        z=tuple(R['point'])
        return (len(z)==n and all(exact_scalar(x) for x in z) and exact_scalar(R['value']) and
                v==c and all(dot(a,z)<=d for a,d in zip(A,b)) and dot(y,b)==dot(c,z)==R['value'])
    except (KeyError,TypeError,ValueError,IndexError):return False


def vertexize(A,b,x,n):
    """Walk along exact nullspace directions of tight rows, not assignments."""
    x=tuple(map(Q,x));assert all(dot(a,x)<=c for a,c in zip(A,b))
    while True:
        I=[a for a,c in zip(A,b) if dot(a,x)==c];N=mat(I,n).nullspace()
        if not N:return x
        v=tuple(map(Q,N[0]));steps=[(c-dot(a,x))/dot(a,v) for a,c in zip(A,b) if dot(a,v)>0]
        if not steps:raise Refusal('unbounded vertexization direction')
        t=min(steps);assert t>0
        x=tuple(a+t*b for a,b in zip(x,v));assert all(dot(a,x)<=c for a,c in zip(A,b))


def core_relaxation(A,b,n,d,lp_cap=None):
    """Reference exact mixed-integer feasibility on the acquired finite rows.
    d=0 LP; d=1 two support bounds, NO enumeration; d>=2 certified branch
    tree on core coordinates ONLY. The theoretical algorithm uses fixed-dimension MILP.
    """
    A=tuple(map(tuple,A));b=tuple(b);Z=(0,)*n;calls=0;branches=0;stack=[(A,b,())];tree={}
    def lp(R,c,v):
        nonlocal calls
        if lp_cap is not None and calls>=lp_cap:raise Refusal('core LP budget',calls=calls,branches=branches)
        calls+=1
        try:P=certified_lp(R,c,n,v)
        except Refusal as e:raise Refusal(str(e),calls=calls,branches=branches) from e
        assert verify_lp(R,c,v,P);return P
    def pinned(R,c,i,k):
        a=tuple(int(j==i) for j in range(n));return R+(a,tuple(-x for x in a)),c+(k,-k)
    if d==1:
        e=(1,)+(0,)*(n-1);P=lp(A,b,e)
        if P['status']=='EMPTY':return dict(status='EMPTY',calls=calls,branches=0,certificate=P,certificate_kind='rank-one LP')
        Q0=lp(A,b,tuple(-x for x in e));assert Q0['status']=='OPT'
        l=-Q0['value'].__floor__();u=P['value'].__floor__()
        if l>u:return dict(status='EMPTY',calls=calls,branches=0,interval=(l,u),certificate=(Q0,P),certificate_kind='rank-one interval')
        k=min(max(0,l),u);R,c=pinned(A,b,0,k);P=lp(R,c,Z);assert P['status']=='OPT'
        return dict(status='POINT',point=vertexize(R,c,P['point'],n),calls=calls,branches=0,interval=(l,u))
    while stack:
        R,c,path=stack.pop();P=lp(R,c,Z)
        if P['status']=='EMPTY':tree[path]=('leaf',P);continue
        x=vertexize(R,c,P['point'],n)
        i=next((j for j in range(d) if x[j].denominator!=1),None)
        if i is None:
            # A vertex of full R is a vertex of its fixed-core fibre as well.
            return dict(status='POINT',point=x,calls=calls,branches=branches)
        a=tuple(int(j==i) for j in range(n));k=x[i].__floor__();branches+=1
        tree[path]=('split',i,k)
        stack.append((R+(tuple(-v for v in a),),c+(-k-1,),path+(1,)))
        stack.append((R+(a,),c+(k,),path+(0,)))
    return dict(status='EMPTY',calls=calls,branches=branches,certificate=tree,certificate_kind='core split tree')


def verify_core_no(A,b,n,d,R):
    """Replay a complete core-only split tree or rank-one interval exclusion."""
    try:
        A=tuple(map(tuple,A));b=tuple(b)
        if not linear_carrier(A,b,n) or type(d) is not int or not 0<=d<=n or R['status']!='EMPTY':return False
        Z=(0,)*n;kind=R['certificate_kind'];C=R['certificate']
        if kind=='rank-one LP':return d==1 and C['status']=='EMPTY' and verify_lp(A,b,(1,)+(0,)*(n-1),C)
        if kind=='rank-one interval':
            if d!=1:return False
            L,U=C;v=(1,)+(0,)*(n-1)
            return L['status']==U['status']=='OPT' and verify_lp(A,b,tuple(-x for x in v),L) and verify_lp(A,b,v,U) and -L['value'].__floor__()>U['value'].__floor__()
        if kind!='core split tree' or not isinstance(C,dict):return False
        if any(type(path) is not tuple or any(type(bit) is not int or bit not in (0,1) for bit in path) for path in C):return False
        stack=[((),A,b)];seen=set()
        while stack:
            path,T,c=stack.pop();seen.add(path);node=C.get(path)
            if not node:return False
            if node[0]=='leaf':
                if len(node)!=2:return False
                P=node[1]
                if P['status']!='EMPTY' or not verify_lp(T,c,Z,P):return False
            elif node[0]=='split':
                _,i,k=node
                if type(i) is not int or not 0<=i<d or type(k) is not int:return False
                a=tuple(int(j==i) for j in range(n))
                stack.extend(((path+(0,),T+(a,),c+(k,)),(path+(1,),T+(tuple(-x for x in a),),c+(-k-1,))))
            else:return False
        return seen==set(C)
    except (KeyError,TypeError,ValueError,IndexError):return False


def simple_walks(W):
    """Split a directed closed walk into actual simple directed cycles."""
    V=[W[0][0]];P=[];pos={V[0]:0}
    for e in W:
        assert V[-1]==e[0];v=e[1];P.append(e)
        if v in pos:
            j=pos[v];yield tuple(P[j:]);P=P[:j]
            for w in V[j+1:]:del pos[w]
            V=V[:j+1]
        else:pos[v]=len(V);V.append(v)
    assert not P and len(V)==1


def cut_from_walk(B,base,basis,W):
    w=[0]*len(base);pos={e:i for i,e in enumerate(B['chords'])}
    for u,v,weight,res,e,s in W:
        if e in pos:w[pos[e]]+=s
    a=tuple(dot(w,v)//6 for v in basis);b=(len(W)-dot(w,base))//6
    assert all(dot(w,v)%6==0 for v in basis)
    return a,b,tuple(w)


def verify_source_row(B,base,basis,receipt):
    try:
        a,b,w,W=receipt;a=tuple(a);w=tuple(w);W=tuple(map(tuple,W));base=tuple(base);basis=tuple(map(tuple,basis));r=len(B['target'])
        if (len(base)!=r or any(type(x) is not int for x in base) or
            any((x-y)%6 for x,y in zip(base,crt_base(B))) or
            any(len(v)!=r or any(type(x) is not int or x%6 for x in v) for v in basis) or
            not linear_carrier((a,),(b,),len(basis),integral=True) or
            len(w)!=r or any(type(x) is not int for x in w) or not W):return False
        for u,v,_,_,e,s in W:
            if type(e) is not int or not 0<=e<len(B['edges']) or type(s) is not int or s not in (-1,1):return False
            if type(u) is not int or type(v) is not int or (u,v)!=(B['edges'][e] if s==1 else B['edges'][e][::-1]):return False
        if len({x[0] for x in W})!=len(W) or not all(x[1]==y[0] for x,y in zip(W,W[1:]+W[:1])):return False
        return cut_from_walk(B,base,basis,W)==(a,b,w)
    except (KeyError,TypeError,ValueError,IndexError):return False


def active_cycle_basis(B,base,basis,z,U,d):
    """Acquire independent tight cycle normals in a fixed-core fibre using
    only the actual rounded separator. Return NOT_VERTEX with a feasible
    segment if the supplied rational point is not a fibre vertex.
    """
    z=tuple(map(Q,z));h=len(basis);r=len(base);k=h-d;T=U[:,d:];rows=[];projected=[];calls=0
    def period(x):return tuple(base[i]+sum(v[i]*a for v,a in zip(basis,x)) for i in range(r))
    if rounded_separator(B,period(z))['status']!='PASS':raise ValueError('infeasible rounded point')
    D=lcm(*(a.denominator for a in z)) if z else 1
    while len(rows)<k:
        v=mat(projected,k).nullspace()[0];delta=tuple(map(Q,T*v))
        M=sum(abs(sum(v[i]*a for v,a in zip(basis,delta)))/6 for i in range(r));eps=1/(2*D*(1+M))
        for sg in (1,-1):
            x=tuple(a+sg*eps*b for a,b in zip(z,delta));R=rounded_separator(B,period(x));calls+=1
            if R['status']=='PASS':continue
            for W in simple_walks(R['walk']):
                a,b,w=cut_from_walk(B,base,basis,W)
                if dot(a,x)<=b:continue
                assert dot(a,z)==b and verify_source_row(B,base,basis,(a,b,w,W))
                p=tuple(map(int,(mat([a],h)*T).row(0)))
                assert dot(p,tuple(map(Q,v)))!=0
                rows.append((a,b,w,W));projected.append(p);break
            else:raise AssertionError('simple walk separation')
            break
        else:return dict(status='NOT_VERTEX',direction=delta,epsilon=eps,calls=calls)
    assert mat(projected,k).rank()==k
    return dict(status='VERTEX',rows=tuple(rows),projected=tuple(projected),calls=calls)


def lazy_core(B,base=None,basis=None,cut_cap=200,integer_cap=None,lp_cap=1000,use_signed=True):
    """Acquire a coupled integer core in a complete or conditional CRT lattice.
    Reference outer cutting-plane loop; no cycle enumeration. Every NO is from
    valid rounded cuts + exact LP/rounding arithmetic; every YES is a source lift.
    Caps and unverified numerical proposals refuse. The polynomial theorem uses
    the complete rounded extended LP and fixed-integer-dimension MILP instead.
    """
    base=crt_base(B) if base is None else tuple(base);r=len(base)
    basis=tuple(tuple(6*int(i==j) for i in range(r)) for j in range(r)) if basis is None else tuple(map(tuple,basis));h=len(basis)
    if r!=len(B['target']) or any(len(v)!=r or any(type(x) is not int or x%6 for x in v) for v in basis) or any(type(x) is not int for x in base) or any((a-b)%6 for a,b in zip(base,crt_base(B))):raise ValueError('CRT chart')
    if mat(basis,r).rank()!=h:raise ValueError('dependent basis')
    learned={};history=[];receipts=[];core=[];U=Matrix.eye(h);d=0;cuts=0;calls=0;branches=0;signed=0
    def stats():return dict(integer_rank=d,core_steps=len(history),cuts=cuts,lp_calls=calls,core_branches=branches,signed_solves=signed,history=tuple(history),receipts=tuple(receipts),core_transform=tuples(U))
    if not h:
        R=difference_lift(B,base);return dict(R,status='SAT' if R['status']=='SAT' else 'UNSAT',period=base,**stats())
    for i,L in enumerate(B['length']):
        for s in (-1,1):
            a=tuple(s*v[i]//6 for v in basis);b=(L-s*base[i])//6
            if not any(a) and b<0:return dict(status='UNSAT',reason='constant fundamental cycle',**stats())
            if any(a):learned[a]=min(learned.get(a,b),b)
    try:
        while True:
            A=tuple(learned);b=tuple(learned.values());T=tuples(mat(A,h)*U)
            if use_signed and not d and all(is_signed_row(a) for a in T):
                R=signed_solve(T,b,h);signed+=1
                if R['status']=='UNSAT':return dict(status='UNSAT',reason=R['reason'],certificate=R,**stats())
                y=tuple(map(Q,R['point']))
            else:
                try:R=core_relaxation(T,b,h,d,None if lp_cap is None else lp_cap-calls)
                except Refusal as e:
                    calls+=e.calls;branches+=e.branches;raise
                calls+=R['calls'];branches+=R['branches']
                if R['status']=='EMPTY':
                    assert verify_core_no(T,b,h,d,R)
                    return dict(status='UNSAT',reason='acquired integer-core relaxation',certificate=R,**stats())
                y=R['point']
            z=tuple(dot(row,y) for row in tuples(U));t=tuple(base[i]+sum(v[i]*x for v,x in zip(basis,z)) for i in range(r))
            V=rounded_separator(B,t)
            if V['status']=='CUT':
                if cut_cap is not None and cuts>=cut_cap:raise Refusal('cycle acquisition budget')
                for W in simple_walks(V['walk']):
                    a,c,w=cut_from_walk(B,base,basis,W)
                    if dot(a,z)>c:
                        assert verify_source_row(B,base,basis,(a,c,w,W))
                        if not any(a):return dict(status='UNSAT',reason='constant rounded cut',certificate=(a,c,w,W),**stats())
                        assert a not in learned or c<learned[a]
                        learned[a]=c;receipts.append((a,c,w,W));cuts+=1;break
                else:raise AssertionError('walk decomposition failed')
                continue
            if all(x.denominator==1 for x in y):
                R=difference_lift(B,tuple(map(int,t)));assert R['status']=='SAT'
                return dict(R,period=tuple(map(int,t)),point=tuple(map(int,z)),**stats())
            assert all(x.denominator==1 for x in y[:d])
            # Active rows of a vertex in the current relaxation. Since the
            # point passes the exact separator it is a vertex of the full fibre.
            ids=[i for i,a in enumerate(T) if dot(a,y)==b[i]]
            F=mat([T[i][d:] for i in ids],h-d);I=F.T.rref()[1]
            if len(I)!=h-d:raise Refusal('no certified fibre vertex')
            Q1=[ids[i] for i in I];rows=[T[i][d:] for i in Q1]
            X=minimal_defect(rows,h-d);assert X is not None
            J,cert=X;bad=[A[Q1[j]] for j in J];new=core+bad
            V,d1=core_chart(new,h);assert d1==d+len(J)
            if integer_cap is not None and d1>integer_cap:raise Refusal('integer-core rank budget')
            history.append(dict(previous_rank=d,new_rank=d1,original_rows=tuple(bad),projected_rows=tuple(rows[j] for j in J),defect=cert,point=z,previous_transform=tuples(U)))
            core,U,d=new,V,d1
    except Refusal as e:return dict(status='UNRESOLVED',reason=str(e),**stats())


def partial_signed_extension(rows,rhs,d,h,residue):
    """Explicit parity-sector projection of integer signed-potential tails.
    x=2*k+residue, with d integer k; all added variables REAL. Return
    sparse linear inequalities on k and auxiliaries. See OG.32.
    """
    A=tuple(map(tuple,rows));b=tuple(rhs);r=tuple(residue);n=h-d
    if type(d) is not int or not 0<=d<=h or len(r)!=d or any(type(x) is not int or x not in (0,1) for x in r) or not linear_carrier(A,b,h,integral=True) or any(not is_signed_row(a[d:]) for a in A):raise ValueError('integer partial signed carrier')
    out=[];arcs=[];N=d
    def new(k):
        nonlocal N
        I=tuple(range(N,N+k));N+=k;return I
    def add(terms,c):
        R={}
        for i,v in terms:R[i]=R.get(i,0)+v
        out.append((tuple(sorted((i,x) for i,x in R.items() if x)),c))
    def node(i,s):return 2*i+int(s<0)
    for a,c in zip(A,b):
        v=tuple(2*x for x in a[:d]);c-=dot(a[:d],r);T=[(i,s) for i,s in enumerate(a[d:]) if s]
        if not T:add(enumerate(v),c)
        elif len(T)==1:
            i,s=T[0];arcs.append((node(i,-s),node(i,s),tuple(2*x for x in v),2*c))
        else:
            (i,s),(j,t)=T;u=node(j,-t);w=node(i,s)
            arcs.extend(((u,w,v,c),(w^1,u^1,v,c)))
    # Ordinary signed graph potentials enforce real feasibility.
    p=new(2*n);uvars=new(n)
    for u,v,a,c in arcs:add([*enumerate(a),(p[v],1),(p[u],-1)],c)
    for s in range(2*n):
        P=new(4*n)
        add([(P[2*s],1)],0);add([(P[2*s],-1)],0)
        for u,v,a,c in arcs:
            for r0 in (0,1):add([*enumerate(a),(P[2*v+((r0+c)%2)],1),(P[2*u+r0],-1)],c)
        # All paths to opposite sign bound the appropriate rounded unary
        # interval. Unreachable residue states can be raised independently.
        for r0 in (0,1):add([(uvars[s//2],2 if s%2 else -2),(P[2*(s^1)+r0],-1)],-r0)
    return dict(variables=N,integers=d,rows=tuple(out),residue=r)


def signed_equality_projection(rows,rhs,d,h):
    """Eliminate signed tail equalities by tree transport and parity pins.
    The projection on the core is exactly affine equalities/congruences.
    Each returned affine expression has coefficients (constant, core...).
    """
    A=tuple(map(tuple,rows));b=tuple(rhs);n=h-d
    if type(d) is not int or not 0<=d<=h or not linear_carrier(A,b,h,integral=True) or any(not is_signed_row(a[d:]) for a in A):raise ValueError('integer signed equality carrier')
    adj=[[] for _ in range(n)];T=[]
    def scale(a,k):return tuple(k*x for x in a)
    def add(a,b):return tuple(x+y for x,y in zip(a,b))
    for a,c in zip(A,b):
        terms=tuple((i,s) for i,s in enumerate(a[d:]) if s);f=(c,)+tuple(-x for x in a[:d]);T.append((terms,f))
        if len(terms)==2:
            (i,s),(j,t)=terms;adj[i].append((j,-s*t,scale(f,t)));adj[j].append((i,-s*t,scale(f,s)))
    root={};sign={};offset={};pins={};eq=[];cong=[]
    for i in range(n):
        if i in root:continue
        root[i]=i;sign[i]=1;offset[i]=(0,)*(d+1);Q0=[i]
        for u in Q0:
            for v,s,f in adj[u]:
                if v not in root:
                    root[v]=i;sign[v]=s*sign[u];offset[v]=add(scale(offset[u],s),f);Q0.append(v)
    for terms,f in T:
        if not terms:eq.append(f);continue
        r=root[terms[0][0]];assert all(root[i]==r for i,s in terms)
        k=sum(s*sign[i] for i,s in terms)
        for i,s in terms:f=add(f,scale(offset[i],-s))
        if not k:eq.append(f);continue
        if k<0:k=-k;f=scale(f,-1)
        assert k in (1,2)
        if r not in pins:pins[r]=(k,f)
        else:
            q,g=pins[r];eq.append(add(scale(f,q),scale(g,-k)))
    for k,f in pins.values():
        if k==2:cong.append((2,f))
    return dict(d=d,h=h,root=tuple(root[i] for i in range(n)),sign=tuple(sign[i] for i in range(n)),offset=tuple(offset[i] for i in range(n)),pins=pins,equalities=tuple(eq),congruences=tuple(cong),rows=A,rhs=b)


def lift_signed_equalities(C,x,free=None):
    x=tuple(x);d=C['d'];free={} if free is None else dict(free)
    if len(x)!=d or any(type(a) is not int for a in x):raise ValueError('integer core')
    roots=set(C['root'])-set(C['pins'])
    if any(type(r) is not int or r not in roots or type(v) is not int for r,v in free.items()):raise ValueError('integer free roots')
    def val(f):return f[0]+dot(f[1:],x)
    if any(val(f) for f in C['equalities']) or any(val(f)%k for k,f in C['congruences']):return None
    Y={r:val(f)//k for r,(k,f) in C['pins'].items()}
    y=tuple(s*(Y[r] if r in Y else free.get(r,0))+val(f) for r,s,f in zip(C['root'],C['sign'],C['offset']))
    assert all(dot(a,x+y)==b for a,b in zip(C['rows'],C['rhs']))
    return y


def equality_core_lattice(C):
    """Full affine core lattice via Smith, with one uniquely determined
    auxiliary integer per congruence. No parity-sector enumeration.
    """
    d=C['d'];eq=C['equalities'];cong=C['congruences'];m=len(cong);n=d+m
    A=[f[1:]+(0,)*m for f in eq];rhs=[-f[0] for f in eq]
    for i,(k,f) in enumerate(cong):
        A.append(f[1:]+tuple(-k*int(i==j) for j in range(m)));rhs.append(-f[0])
    if not A:return (0,)*d,tuples(Matrix.eye(d))
    D,P,U=snf_rows(A,n);b=P*Matrix(len(rhs),1,rhs);z=[0]*n;r=0
    for i in range(min(len(A),n)):
        a=int(D[i,i]);
        if not a:break
        if int(b[i])%a:return None
        z[i]=int(b[i])//a;r+=1
    if any(b[i] for i in range(r,len(rhs))):return None
    p=tuple(map(int,U*Matrix(n,1,z)))[:d];K=tuple(tuple(int(U[i,j]) for i in range(d)) for j in range(r,n))
    assert mat(K,d).rank()==len(K) # auxiliary quotient is uniquely determined
    assert lift_signed_equalities(C,p) is not None
    for v in K:assert lift_signed_equalities(C,tuple(a+b for a,b in zip(p,v))) is not None
    return p,K


def fractional_vertex_cut(rows,rhs,x):
    """Exact missing-digit CG cut from a fractional vertex of integer rows.
    Pick a nonintegral Smith coordinate; reduce its row coefficients modulo
    the corresponding invariant factor to get NONNEGATIVE multipliers.
    """
    A=tuple(map(tuple,rows));b=tuple(rhs);x=tuple(map(Q,x));n=len(x)
    if not linear_carrier(A,b,n,integral=True):raise ValueError('integer cut carrier')
    if all(v.denominator==1 for v in x):raise ValueError('not fractional')
    if any(dot(a,x)>c for a,c in zip(A,b)):raise ValueError('not feasible')
    tight=[i for i,a in enumerate(A) if dot(a,x)==b[i]];I=mat([A[i] for i in tight],n).T.rref()[1]
    if len(I)!=n:raise ValueError('not vertex')
    J=tuple(tight[i] for i in I);B=[A[i] for i in J];D,P,U=snf_rows(B,n)
    y=U.inv()*Matrix(n,1,x);i=next(j for j,v in enumerate(y) if v.q!=1)
    d=int(D[i,i]);c=tuple(int(P[i,j])*(1 if d>0 else -1) for j in range(n));d=abs(d);assert d>1
    r=tuple(v%d for v in c);N=tuple(sum(v*A[j][k] for j,v in zip(J,r)) for k in range(n));assert all(a%d==0 for a in N)
    a=tuple(v//d for v in N);beta=Q(sum(v*b[j] for j,v in zip(J,r)),d);q=beta.__floor__()
    assert dot(a,x)==beta and beta.denominator!=1 and dot(a,x)>q
    return dict(normal=a,bound=q,indices=J,divisor=d,remainders=r,point=x)


def verify_fractional_cut(A,b,R):
    """Check a CG consequence only after establishing its integer normal.
    In particular, checking just d*a=sum(r_i*A_i) is unsound for rational a.
    """
    try:
        A=tuple(map(tuple,A));b=tuple(b);J=tuple(R['indices']);d=R['divisor'];r=tuple(R['remainders']);a=tuple(R['normal']);c=R['bound'];x=tuple(R['point']);n=len(x)
        return (linear_carrier(A,b,n,integral=True) and len(a)==n and all(type(v) is int for v in a) and
                type(c) is int and type(d) is int and d>1 and all(exact_scalar(v) for v in x) and
                len(J)==len(r) and all(type(j) is int and 0<=j<len(A) for j in J) and
                all(type(q) is int and 0<=q<d for q in r) and
                tuple(d*v for v in a)==tuple(sum(q*A[j][k] for j,q in zip(J,r)) for k in range(n)) and
                c==sum(q*b[j] for j,q in zip(J,r))//d and
                all(dot(row,x)<=bound for row,bound in zip(A,b)) and dot(a,x)>c)
    except (KeyError,TypeError,ValueError,IndexError):return False


def digit_cut_solve(B,base=None,basis=None,cut_cap=200,digit_cap=32):
    """Separate exact rounded source cycles and then actual Smith CG cuts.
    NO is a certified real LP contradiction on valid integer cuts; no core
    values are enumerated. Budget refusal is not NO. No uniform iteration bound.
    """
    base=crt_base(B) if base is None else tuple(base);r=len(base)
    K=tuple(tuple(6*int(i==j) for i in range(r)) for j in range(r)) if basis is None else tuple(map(tuple,basis));h=len(K)
    if r!=len(B['target']) or any(len(v)!=r or any(type(x) is not int or x%6 for x in v) for v in K) or any(type(x) is not int for x in base) or any((a-b)%6 for a,b in zip(base,crt_base(B))) or mat(K,r).rank()!=h:raise ValueError('CRT chart')
    A=[];b=[];log=[];cycles=digits=calls=0
    def report(**kw):return dict(kw,cycles=cycles,digits=digits,lp_calls=calls,rows=tuple(A),rhs=tuple(b),log=tuple(log))
    if not h:
        R=difference_lift(B,base);return report(status='SAT' if R['status']=='SAT' else 'UNSAT',period=base,certificate=R)
    for i,L in enumerate(B['length']):
        for s in (-1,1):A.append(tuple(s*v[i]//6 for v in K));b.append((L-s*base[i])//6)
    try:
        while True:
            calls+=1;P=certified_lp(A,b,h,(0,)*h);assert verify_lp(A,b,(0,)*h,P)
            if P['status']=='EMPTY':return report(status='UNSAT',certificate=P)
            x=vertexize(A,b,P['point'],h);t=tuple(base[i]+sum(v[i]*z for v,z in zip(K,x)) for i in range(r));R=rounded_separator(B,t)
            if R['status']=='CUT':
                if cycles>=cut_cap:raise Refusal('source cut cap')
                for W in simple_walks(R['walk']):
                    a,c,w=cut_from_walk(B,base,K,W)
                    if dot(a,x)>c:
                        rec=(a,c,w,W);assert verify_source_row(B,base,K,rec);A.append(a);b.append(c);log.append(('source',rec));cycles+=1;break
                else:raise AssertionError('source cut')
                continue
            if all(v.denominator==1 for v in x):
                R=difference_lift(B,tuple(map(int,t)));assert R['status']=='SAT';return report(status='SAT',period=tuple(map(int,t)),signs=R['signs'])
            if digits>=digit_cap:raise Refusal('Smith digit cut cap')
            D=fractional_vertex_cut(A,b,x);assert verify_fractional_cut(A,b,D);A.append(D['normal']);b.append(D['bound']);log.append(('digit',D));digits+=1
    except Refusal as e:return report(status='UNRESOLVED',reason=str(e))
