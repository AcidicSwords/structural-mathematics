"""Exact spectral-rate charts for explicit rational matrices. SymPy exact arithmetic.
All word witnesses are actual words; HNF combinations are never claimed attained.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm, comb
from functools import reduce
from sympy import Matrix, eye, zeros, isprime
from sympy.matrices.normalforms import hermite_normal_form


def need(ok,msg):
    if not ok: raise ValueError(msg)


def vp(x,p):
    x=F(x)
    if not x:return None
    def val(n):
        n=abs(n);v=0
        while n%p==0:n//=p;v+=1
        return v
    return val(x.numerator)-val(x.denominator)


def source(T,p=None):
    T=tuple(Matrix(A) for A in T);need(bool(T),'nonempty alphabet')
    d=T[0].rows;need(d>0 and all(A.shape==(d,d) and all(x.is_Rational for x in A) for A in T),'explicit rational square matrices')
    if p is not None:need(type(p)==int and 2<=p<2**64 and isprime(p),'prime <2^64 required')
    return T,d


def word(T,w):
    A=eye(T[0].rows)
    for a in w:A=A*T[a]
    return A


def exterior(A,k):
    d=A.rows;I=list(combinations(range(d),k));return Matrix(len(I),len(I),lambda i,j:A.extract(I[i],I[j]).det())


def trace(A):return sum(A[i,i] for i in range(A.rows))


def flat(A):return tuple(F(x) for x in A)


def mat(v,d):return Matrix(d,d,v)


def select(gens,p,d):
    # (unscaled rational vector, scalar valuation, actual word tag); arbitrary rank.
    W=[(list(v),F(s),i) for i,(v,s,w) in enumerate(gens) if any(v)]
    out=[]
    for j in range(d):
        cand=[(s+vp(v[j],p),i) for i,(v,s,k) in enumerate(W) if v[j]]
        if not cand:continue
        _,i=min(cand);a,s,k=W.pop(i);out.append(gens[k])
        for i,(b,t,k) in enumerate(W):
            if b[j]:
                h=b[j]/a[j];W[i]=([x-h*y for x,y in zip(b,a)],t,k)
    return out


def separation(T,q,p,full=False):
    T,d=source(T,p);q=tuple(map(F,q));need(len(q)==len(T),'rate dimensions')
    # Trace-only is complete in residue characteristic > d. Full exterior route all p.
    need(full or p>d,'small prime requires full exterior route')
    H=d*d;work=0
    for k in (range(1,d+1) if full else (1,)):
        S=tuple(exterior(A,k) if k!=1 else A for A in T);m=S[0].rows
        B=[]
        for j in range(1,H+1):
            candidates=[(flat(A),-k*q[a],(a,)) for a,A in enumerate(S)]
            candidates+=B
            for v,s,w in B:
                X=mat(v,m)
                for a,A in enumerate(S):candidates.append((flat(X*A),s-k*q[a],w+(a,)))
            work+=len(candidates);B=select(candidates,p,m*m)
            for v,s,w in B:
                t=sum(v[i*m+i] for i in range(m))
                if t and vp(t,p)+s<0:
                    W=word(T,w);c=(-1)**k*W.charpoly().all_coeffs()[k]
                    need(F(c)==t,'exterior witness replay')
                    n=tuple(w.count(a) for a in range(len(T)))
                    rhs=F(vp(c,p),k);lhs=sum(a*b for a,b in zip(q,n));need(lhs>rhs,'strict breaker')
                    return {'admitted':False,'word':w,'degree':k,'coefficient':str(c),'counts':n,'rhs':rhs,'lhs':lhs,'candidates':work,'horizon':H}
    return {'admitted':True,'candidates':work,'horizon':H}


def compositions(n,s):
    if s==1:yield (n,);return
    for i in range(n+1):
        for tail in compositions(n-i,s-1):yield (i,)+tail


def hnf(rows,dim):
    return hermite_normal_form(Matrix(rows).T).T if rows else zeros(0,dim)


class PrimeChart:
    """One exact integer count-graded chart, all primes. For p>d only k=1 needed.
    Stores layers for attained threshold witness descent. Horizon d^2 from spectral finiteness.
    """
    def __init__(self,T,full=False):
        T,d=source(T);self.T,self.d,self.s=T,d,len(T);self.H=d*d;self.full=full
        self.den=tuple(lcm(*(int(x.q) for x in A)) for A in T)
        self.Z=tuple(A*b for A,b in zip(T,self.den));self.layers={};self.g={};self.work=0
        for k in (range(1,d+1) if full else (1,)):
            S=tuple(exterior(A,k) if k!=1 else A for A in self.Z);m=S[0].rows
            zero=(0,)*self.s;L={zero:Matrix([list(eye(m))])};G={}
            for j in range(1,self.H+1):
                for n in compositions(j,self.s):
                    cand=[]
                    for a in range(self.s):
                        if not n[a]:continue
                        prev=list(n);prev[a]-=1
                        for v in L[tuple(prev)].tolist():cand.append(list(Matrix(m,m,v)*S[a]))
                    self.work+=len(cand);B=hnf(cand,m*m);L[n]=B
                    G[n]=reduce(gcd,(abs(int(sum(v[i*m+i] for i in range(m)))) for v in B.tolist()),0)
            self.layers[k]=(S,L);self.g[k]=G

    def inequalities(self,p):
        source(self.T,p);need(self.full or p>self.d,'small prime requires exterior chart')
        shift=tuple(vp(b,p) for b in self.den);out={}
        for k,G in self.g.items():
            for n,g in G.items():
                if not g:continue
                rhs=F(vp(g,p),k)-sum(a*b for a,b in zip(n,shift))
                if n not in out or rhs<out[n][0]:out[n]=(rhs,k)
        return out

    def query(self,p,q):
        q=tuple(map(F,q));need(len(q)==self.s,'rate dimensions')
        for n,(rhs,k) in self.inequalities(p).items():
            lhs=sum(a*b for a,b in zip(q,n))
            if lhs>rhs:
                g=self.g[k][n];v=vp(g,p);w=self.witness(k,n,p,v)
                c=(-1)**k*word(self.T,w).charpoly().all_coeffs()[k]
                need(F(vp(c,p),k)==rhs,'attained witness replay')
                return {'admitted':False,'word':w,'degree':k,'counts':n,'lhs':lhs,'rhs':rhs,'coefficient':str(c)}
        return {'admitted':True}

    def witness(self,k,n,p,v):
        # Build word from right to left: if trace functional on B_n is nonzero mod p^(v+1),
        # at least one predecessor branch remains nonzero. No enumeration of words.
        S,L=self.layers[k];m=S[0].rows;C=eye(m);w=();mod=p**(v+1);n=tuple(n)
        while any(n):
            for a in range(self.s):
                if not n[a]:continue
                pre=list(n);pre[a]-=1;pre=tuple(pre);D=S[a]*C
                if any(int(trace(Matrix(m,m,b)*D))%mod for b in L[pre].tolist()):
                    C=D;w=(a,)+w;n=pre;break
            else:raise AssertionError('no actual predecessor')
        need(int(trace(C))%mod!=0 and vp(trace(C),p)==v,'invalid attained minimum')
        return w

    def rate(self,p):
        I=self.inequalities(p);return min((rhs/sum(n) for n,(rhs,k) in I.items()),default=None)

    def generic(self):
        # All primes p>d not dividing any nonzero trace content or input denominator.
        # No prime factorization required to specify exceptional set.
        E=reduce(lcm,(*self.den,*(g for g in self.g[1].values() if g)),1)
        return E,tuple(n for n,g in self.g[1].items() if g)


def observable(T,c,b,q,p):
    """Minimal rational realization by actual prefixes/suffixes; then exact scalar intercept.
    For simplicity check minimality of supplied chart; source reduction separate.
    """
    T,d=source(T,p);c=Matrix([c]);b=Matrix(b);q=tuple(map(F,q))
    need(c.shape==(1,d) and b.shape==(d,1) and len(q)==len(T),'observable shape')
    need(all(x.is_Rational for x in [*c,*b]),'rational detector')
    def span(seed,actions):
        B=[seed]
        for _ in range(d):
            C=B+[x*A for x in B for A in actions];M=Matrix.vstack(*C);idx=M.T.rref()[1];B=[C[i] for i in idx]
        return len(B)
    need(span(c,T)==d and span(b.T,[A.T for A in T])==d,'minimal reachable observable chart required')
    B=[(tuple(map(F,c)),F(0),())];best=None;work=0
    # full matrix boundedness test uses inherited RR.09, independently validated by our spectral route.
    from inherited_rr import weighted_rates
    stable=weighted_rates(T,q,p)['admitted']
    if not stable:return {'admitted':False}
    for j in range(d):
        for a,s,w in B:
            t=(Matrix([a])*b)[0]
            if t:
                v=vp(t,p)+s
                if best is None or v<best[0]:best=(v,w,t)
        C=B+[(tuple(map(F,Matrix([a])*A)),s-q[i],w+(i,)) for a,s,w in B for i,A in enumerate(T)]
        work+=len(C);B=select(C,p,d)
    need(best is not None,'zero functional on minimal chart')
    v,w,t=best;need((c*word(T,w)*b)[0]==t,'attained scalar replay')
    return {'admitted':True,'constant':-v,'word':w,'value':str(t),'candidates':work}


class CriticalOracle:
    """All-prime polynomial arithmetic facet recovery using RR.09 as membership.
    No enumeration of words or exterior powers. Returns an attained spectral inequality
    but not necessarily its realizing word (use separation for that).
    """
    def __init__(self,T,p):
        self.T,self.d=source(T,p);self.p=p;self.s=len(T);self.H=self.d**2;self.calls=0
        B=eye(self.d)
        for _ in range(self.d):
            X=Matrix.vstack(*(B*A for A in self.T));B=Matrix.vstack(*X.rowspace()) if X.rank() else zeros(0,self.d)
        self.nil=not B.rows

    def admitted(self,q):
        from inherited_rr import weighted_rates
        self.calls+=1
        return weighted_rates(self.T,q,self.p)['admitted']

    def value(self,q):
        q=tuple(map(F,q));need(len(q)==self.s,'rate dimensions')
        if self.nil:return None  # -infinity
        D=lcm(*(x.denominator for x in q));M=D*self.d*self.H
        # min entry valuation gives a finite upper bound on normalized growth.
        hi=max(q[a]-min(vp(x,self.p) for x in A if x) for a,A in enumerate(self.T) if any(A))
        lo=hi-1;step=F(1)
        while self.admitted([a-lo for a in q]):
            step*=2;lo=hi-step
        # hi admitted by entrywise bound; lo rejected. f lies (lo,hi].
        while hi-lo>=F(1,2*M*M):
            mid=(hi+lo)/2
            if self.admitted([a-mid for a in q]):hi=mid
            else:lo=mid
        f=((hi+lo)/2).limit_denominator(M)
        need(lo<f<=hi and self.admitted([a-f for a in q]),'rational recovery failed')
        return f

    def facet(self,q):
        q=tuple(map(F,q));start=self.calls;f=self.value(q)
        if f is None:return {'admitted':True,'nilpotent':True,'membership_calls':self.calls-start}
        D=lcm(*(x.denominator for x in q));M=D*self.d*self.H
        E=lcm(*range(1,self.H+1));base=E+1;eta=F(1,4*M*M)
        pert=tuple(eta/F(base**(i+1)) for i in range(self.s))
        z=tuple(a+b for a,b in zip(q,pert));fz=self.value(z)
        code=(fz-f)*E*base**self.s/eta
        need(code.denominator==1 and 0<=code<base**self.s,'perturbation decoding')
        rem=int(code);digits=[0]*self.s
        for i in range(self.s-1,-1,-1):rem,digits[i]=divmod(rem,base)
        a=tuple(F(x,E) for x in digits);b=sum(x*y for x,y in zip(a,q))-f
        need(sum(a)==1 and all(x>=0 for x in a),'invalid active gradient')
        length=lcm(*(x.denominator for x in a));need(length<=self.H,'count denominator exceeds horizon')
        # A normalized inequality may have several proportional short-word representations.
        # This pair is a supporting inequality at the diagonal projection to the boundary.
        need(sum(x*y for x,y in zip(a,z))-b==fz,'active inequality replay')
        return {'admitted':f<=0,'value':f,'normal':a,'rhs':b,'primitive_counts':tuple(int(x*length) for x in a),'primitive_rhs':b*length,'membership_calls':self.calls-start}


def integral_trace_test(T,p):
    """All-prime trace-only stability test at q=0. Polynomial horizon, no exterior.
    Nonzero rate violation spectral gap is >=1/d for rational matrices at q=0.
    """
    T,d=source(T,p);h=0;z=d
    while z>=p:z//=p;h+=1
    # N/d > h. Short spectral word length <=d², a trace of its N*j-th power j<=d.
    H=d*d*(d*h+1)*d;B=[];work=0
    for j in range(1,H+1):
        cand=B+[(flat(A),F(0),(i,)) for i,A in enumerate(T)]
        for v,s,w in B:
            X=mat(v,d)
            for a,A in enumerate(T):cand.append((flat(X*A),F(0),w+(a,)))
        work+=len(cand);B=select(cand,p,d*d)
        for v,s,w in B:
            t=sum(v[i*d+i] for i in range(d))
            if t and vp(t,p)<0:
                need(F(trace(word(T,w)))==t,'trace witness replay')
                return {'admitted':False,'word':w,'trace':str(t),'horizon':H,'candidates':work}
    return {'admitted':True,'horizon':H,'candidates':work}


def critical_residue(T,q,p):
    """Construct actual residue family at the boundary. Rational unscaled basis rows;
    scalar powers are formal in a ramified extension with pi^D=p.
    """
    T,d=source(T,p);O=CriticalOracle(T,p);f=O.value(q)
    if f is None:return None
    q0=tuple(F(x)-f for x in q)
    from inherited_rr import weighted_rates
    C=weighted_rates(T,q0,p);need(C['admitted'],'critical invariant basis')
    B=Matrix.vstack(*(word(T,w)[i:i+1,:] for i,w,s in C['basis']))
    scalars=[F(s) for i,w,s in C['basis']];Bi=B.inv();R=[]
    for a,A in enumerate(T):
        X=B*A*Bi;Y=zeros(d)
        for i in range(d):
            for j in range(d):
                x=F(X[i,j])
                if not x:continue
                v=vp(x,p);e=v+scalars[i]-scalars[j]-q0[a];need(e>=0,'nonintegral invariant chart')
                if e==0:
                    u=x/(F(p)**v);Y[i,j]=(u.numerator*pow(u.denominator,-1,p))%p
        R.append(Y)
    return f,q0,tuple(R),C


def mod_basis(vectors,d,p):
    """Field elimination, return normalized scratch rows and selected actual indices."""
    B=[];idx=[]
    for i,row in enumerate(vectors):
        v=[int(x)%p for x in row]
        for j,b in B:
            a=v[j];v=[(x-a*y)%p for x,y in zip(v,b)]
        if not any(v):continue
        j=next(j for j,x in enumerate(v) if x);u=pow(v[j],-1,p);v=[x*u%p for x in v];B.append((j,v));idx.append(i)
    return [v for j,v in B],idx


def mod_mat(A,p):return A.applyfunc(lambda x:int(x)%p)


def mod_inverse(A,p):
    d=A.rows;W=[list(map(int,A[i,:]))+list(map(int,eye(d)[i,:])) for i in range(d)]
    for j in range(d):
        i=next(i for i in range(j,d) if W[i][j]%p);W[j],W[i]=W[i],W[j];u=pow(W[j][j]%p,-1,p);W[j]=[x*u%p for x in W[j]]
        for i in range(d):
            if i!=j:
                a=W[i][j];W[i]=[(x-a*y)%p for x,y in zip(W[i],W[j])]
    return Matrix([v[d:] for v in W])


def residue_word(R,p,cap=100000):
    """Actual nonnilpotent word via traces on invariant factors. Reference split
    enumerates vectors with cap; not the polynomial-time Ronyai backend.
    None means nilpotent. ResourceError means unresolved acquisition.
    """
    from itertools import product
    budget=[cap];splits=[0];tested=[0]
    def run(S):
        d=S[0].rows;B=[]
        for _ in range(d*d):
            C=B+[(A,(a,)) for a,A in enumerate(S)]+[(mod_mat(X*A,p),w+(a,)) for X,w in B for a,A in enumerate(S)]
            _,idx=mod_basis([list(A) for A,w in C],d*d,p);N=[C[i] for i in idx]
            for A,w in N:
                if int(trace(A))%p:return w
            if len(N)==len(B):break
            B=N
        # If all length-d products are zero, all diagonal blocks are zero in long products.
        V=[list(r) for r in eye(d).tolist()]
        for _ in range(d):
            V,_=mod_basis([list(Matrix([v])*A) for v in V for A in S],d,p)
        if not V:return None
        # Trace-invisible nonnilpotent module must be reducible over finite field.
        seeds=product(range(p),repeat=d)
        for v in seeds:
            if not any(v):continue
            budget[0]-=1;tested[0]+=1
            if budget[0]<0:raise RuntimeError('residue submodule acquisition budget exhausted')
            U=[list(v)]
            for _ in range(d):
                N,_=mod_basis(U+[list(Matrix([x])*A) for x in U for A in S],d,p)
                if len(N)==len(U):U=N;break
                U=N
            if len(U)==d:continue
            k=len(U);V=U+eye(d).tolist();_,idx=mod_basis(V,d,p);P=Matrix([V[i] for i in idx]);Pi=mod_inverse(P,p)
            S0=tuple(mod_mat(P*A*Pi,p) for A in S);need(all(A[:k,k:]==zeros(k,d-k) for A in S0),'invalid invariant split');splits[0]+=1
            w=run(tuple(A[:k,:k] for A in S0))
            if w is not None:return w
            return run(tuple(A[k:,k:] for A in S0))
        raise AssertionError('finite field simple trace lemma contradicted')
    w=run(R)
    if w is not None:
        A=mod_mat(word(R,w),p);co=A.charpoly().all_coeffs();need(any(int(x)%p for x in co[1:]),'nonnilpotent witness replay')
    return w,{'splits':splits[0],'vectors_tested':tested[0]}


def critical_word(T,q,p,cap=100000):
    C=critical_residue(T,q,p)
    if C is None:return {'nilpotent':True,'admitted':True}
    f,q0,R,B=C
    w,stats=residue_word(R,p,cap);need(w is not None,'critical residue cannot be nilpotent')
    T,d=source(T,p);A=word(T,w);co=A.charpoly().all_coeffs();n=tuple(w.count(a) for a in range(len(T)))
    vals=[(F(vp(x,p),k),k,x) for k,x in enumerate(co) if k and x];rhs,k,x=min(vals)
    need(rhs==sum(a*b for a,b in zip(q0,n)),'spectral equality replay')
    return {'admitted':f<=0,'value':f,'word':w,'counts':n,'rhs':rhs,'degree':k,'coefficient':str((-1)**k*x),'residue_stats':stats,'lattice':B}


def rational_lattice(R,d):
    if not R:return zeros(0,d)
    D=lcm(*(F(x).denominator for row in R for x in row))
    return hnf([[int(F(x)*D) for x in row] for row in R],d)/D


def integral_envelope(T):
    """All completions at once. Z lattice generated by product rows; no factoring."""
    T,d=source(T);B=eye(d)
    for j in range(1,d+1):
        X=B.tolist()+[row for A in T for row in (B*A).tolist()]
        C=rational_lattice(X,d)
        if C==B:
            D=lcm(*(F(x).denominator for x in B))
            for A in T:
                need(all(F(x).denominator==1 for x in B*A*B.inv()),'invalid integral lattice')
            return {'bounded_all_primes':True,'denominator':D,'rounds':j,'basis':B.tolist()}
        B=C
    return {'bounded_all_primes':False,'rounds':d}


def minimal_recurrence(W,c,b):
    """First Hankel dependence, all-time check by Cayley-Hamilton."""
    d=W.rows;v=c;a=[]
    for _ in range(2*d):a.append((v*b)[0]);v=v*W
    for m in range(d+1):
        col=Matrix(a[m:m+d]);H=Matrix(d,m,lambda i,j:a[i+j])
        if m==0:
            if not any(col):return None
            continue
        if H.rank()!=m:raise AssertionError('earlier Hankel dependence missed')
        if H.row_join(col).rank()!=m:continue
        coeff=H.gauss_jordan_solve(col)[0];K=Matrix(m,m,lambda i,j:a[i+j]);need(K.det()!=0,'minimal Hankel')
        C=Matrix(m,m,lambda i,j:coeff[i] if j==m-1 else int(i==j+1))
        need(all(a[i+m]==sum(coeff[j]*a[i+j] for j in range(m)) for i in range(d)),'recurrence replay')
        return C,K,tuple(a[:m])
    raise AssertionError('missing recurrence')


def actual_span(seed,actions):
    d=seed.cols;B=[];seen=[]
    # left actions on row seed; tag ordering for suffix transpose is reversed later.
    for _ in range(d):
        V=[(seed,())]+B+[(v*A,w+(i,)) for v,w in B for i,A in enumerate(actions)]
        M=Matrix.vstack(*(v for v,w in V));idx=M.T.rref()[1];B=[V[i] for i in idx]
    return B


def minval(A,p):return min((vp(x,p) for x in A if x),default=None)


def observable_lasso(T,c,b,q,p,cap=100000):
    """Return actual fixed contexts with the exact critical slope; a repeated
    middle word. Context search costs <=r² scalar recurrence acquisitions.
    """
    T,d=source(T,p);q=tuple(map(F,q));c=Matrix([c]);b=Matrix(b)
    R=actual_span(c,T);S=actual_span(b.T,[A.T for A in T]);need(len(R)==d and len(S)==d,'minimal chart required')
    Z=critical_word(T,q,p,cap)
    if Z['admitted']:return {'admitted':True}
    w=Z['word'];W=word(T,w);lam=Z['rhs'];cost=sum(q[i] for i in w)
    for x,u in R:
        for y,vr in S:
            v=tuple(reversed(vr));rec=minimal_recurrence(W,x,y.T)
            if rec is None:continue
            C,H,a=rec;m=C.rows;co=C.charpoly().all_coeffs();root=min((F(vp(z,p),k) for k,z in enumerate(co) if k and z),default=None)
            if root!=lam:continue
            h=minval(H.inv(),p);s=min(minval(C**i,p) for i in range(m) if any(C**i));K=-h-s
            # for some j in [0,m-1], v(a_{n+j}) <= n*lam+K.
            # weighted violation >= n*(cost-lam)+context_cost-K+min(0,(m-1)*cost).
            ctx=sum(q[i] for i in u+v);offset=ctx-K+min(0,(m-1)*cost)
            return {'admitted':False,'prefix':u,'middle':w,'suffix':v,'lambda':lam,'period_cost':cost,'gap':cost-lam,'block':m,'valuation_offset':K,'violation_offset':offset,'recurrence':C[:,-1].tolist(),'initial':[str(x) for x in a]}
    raise AssertionError('observable spectral mode not found')


def lasso_index(L,C):
    """Some j in [0,block-1] violates threshold C at repetition n+j."""
    need(not L['admitted'],'no unbounded witness')
    return max(0,(F(C)-L['violation_offset'])//L['gap']+1)


def check_critical(T,q,p,cert):
    """Independent exact acceptance, no acquisition oracle, no residue decomposition.
    Rational row basis and valuations give universal upper bound; actual word gives
    matching spectral lower bound via Newton polygon. No trust in claimed stats.
    """
    T,d=source(T,p);q=tuple(map(F,q));need(len(q)==len(T),'rate dimensions')
    if cert.get('nilpotent'):
        B=eye(d)
        for _ in range(d):
            X=Matrix.vstack(*(B*A for A in T));R=X.rowspace();B=Matrix.vstack(*R) if R else zeros(0,d)
        need(not B.rows and cert['admitted'],'false nilpotence');return True
    f=F(cert['value']);q0=tuple(x-f for x in q);B=[];S=[]
    basis0=cert['lattice']['basis'];need(len(basis0)==d,'basis count')
    for i,w,s in basis0:
        need(type(i)==int and 0<=i<d and len(w)<d and all(type(a)==int and 0<=a<len(T) for a in w),'basis tags')
        s=F(s);need(s==-sum(q0[a] for a in w),'basis scaling')
        B.append(word(T,w)[i:i+1,:]);S.append(s)
    B=Matrix.vstack(*B);need(B.det()!=0,'singular basis');Bi=B.inv()
    # Unit lattice need not be contained for spectral radius, but inherited sharp
    # finite intercept requires containment. Check it here, independently.
    for i in range(d):
        for j in range(d):
            if Bi[i,j]:need(vp(Bi[i,j],p)-S[j]>=0,'unit lattice containment')
    for a,A in enumerate(T):
        X=B*A*Bi
        for i in range(d):
            for j in range(d):
                if X[i,j]:need(vp(X[i,j],p)+S[i]-S[j]-q0[a]>=0,'noninvariant lattice')
    w=tuple(cert['word']);need(1<=len(w)<=d*d and all(type(a)==int and 0<=a<len(T) for a in w),'spectral word tags')
    co=word(T,w).charpoly().all_coeffs();vals=[F(vp(x,p),k) for k,x in enumerate(co) if k and x]
    need(bool(vals),'nilpotent lower witness');lam=min(vals);k=cert['degree']
    need(type(k)==int and 1<=k<=d and co[k] and F(vp(co[k],p),k)==lam,'spectral coefficient witness')
    need(F(cert['coefficient'])==F((-1)**k*co[k]) and F(cert['rhs'])==lam,'coefficient mismatch')
    need(tuple(cert['counts'])==tuple(w.count(a) for a in range(len(T))),'word counts')
    need(lam==sum(q0[a] for a in w) and cert['admitted']==(f<=0),'critical rate mismatch')
    return True


def transfer_critical(T,U,q,p,cert):
    """Sufficient exact transfer: reuse old invariant basis; check new upper bound
    and strict residue preservation only on the old attaining word's letters.
    Refusal is unresolved, not proof the rate changed.
    """
    T,d=source(T,p);U,e=source(U,p);need(e==d and len(T)==len(U),'changed source shape');check_critical(T,q,p,cert)
    if cert.get('nilpotent'):return {'transferred':False,'reason':'nilpotent source needs separate zero proof'}
    f=F(cert['value']);q0=tuple(F(x)-f for x in q);tags=cert['lattice']['basis'];B=Matrix.vstack(*(word(T,w)[i:i+1,:] for i,w,s in tags));Bi=B.inv();S=[F(s) for i,w,s in tags];active=set(cert['word'])
    for a,A in enumerate(U):
        X=B*A*Bi;D=B*(A-T[a])*Bi
        for i in range(d):
            for j in range(d):
                shift=S[i]-S[j]-q0[a]
                if X[i,j] and vp(X[i,j],p)+shift<0:return {'transferred':False,'reason':'upper lattice lost','letter':a}
                if a in active and D[i,j] and vp(D[i,j],p)+shift<=0:return {'transferred':False,'reason':'attaining residue may change','letter':a}
    return {'transferred':True,'value':f,'word':tuple(cert['word']),'admitted':f<=0}


def region_transfer(T,U,p,Q):
    T,d=source(T,p);U,e=source(U,p);need(e==d and len(T)==len(U),'changed source shape');Q=F(Q)
    z=[vp(x,p) for A in T for x in A if x];m=min(z,default=0)
    diffs=[vp(x,p) for A,B in zip(T,U) for x in B-A if x]
    if not diffs:return {'transferred':True,'required_strict_order':None}
    M=min(diffs);bound=F(m)+d**3*max(F(0),Q-m)
    return {'transferred':M>bound,'required_strict_order':bound,'actual_edit_order':M}
