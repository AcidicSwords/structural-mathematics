"""Exact finite-rank return operator modules (FI). No entrywise scalarization.
Explicit rational source, formal scalar valuation tags; matrices act on rows.
Source-bound chart replay uses coordinate membership, not the producer elimination.
"""
from robust import (source, select, vp, F, Matrix, eye, zeros, word, need,
                    qcost, val, canonical, weighted_rates)
from spectral import CriticalOracle, critical_word, check_critical


def flat(A): return tuple(map(F,A))
def tagged(A,s,t): return (flat(A),F(s),t)
def tagval(z,p):
    v=val(z[0],p)
    return None if v is None else v+z[1]


def membership(B,p,n):
    """Independent integral-coordinate test on scaled rational independent rows."""
    need(len(B)<=n and all(len(v)==n for v,s,t in B),'basis dimensions')
    if not B:return lambda v,s: not any(v)
    X=Matrix([v for v,s,t in B]); piv=X.rref()[1]
    need(len(piv)==len(B),'dependent basis')
    Xi=X[:,list(piv)].inv()
    def contains(v,s):
        v=Matrix(1,n,list(v));c=v[:,list(piv)]*Xi
        return c*X==v and all(not a or vp(a,p)+s-B[j][1]>=0 for j,a in enumerate(c))
    return contains


def orbit(seeds, step, q, p, n):
    B=select([(tuple(v),F(0),(i,())) for i,v in enumerate(seeds)],p,n)
    for _ in range(n-1):
        D=B+[(tuple(step(v,a)),s-q[a],(i,w+(a,))) for v,s,(i,w) in B for a in range(len(q))]
        N=select(D,p,n)
        if [t for v,s,t in N]==[t for v,s,t in B]:break
        B=N
    return [(i,list(w)) for v,s,(i,w) in B]


def check_orbit(seeds,step,q,p,n,cert):
    need(len(cert)<=n,'orbit rank cap');B=[]
    for i,w in cert:
        need(type(i)==int and 0<=i<len(seeds) and len(w)<n and all(type(a)==int and 0<=a<len(q) for a in w),'orbit actual tag')
        v=tuple(seeds[i]);s=F(0)
        for a in w:v=tuple(step(v,a));s-=q[a]
        B.append((v,s,(i,tuple(w))))
    contains=membership(B,p,n)
    need(all(contains(v,F(0)) for v in seeds),'orbit seed missing')
    need(all(contains(step(v,a),s-q[a]) for v,s,t in B for a in range(len(q))),'orbit closure missing')
    return B


def factor_errors(T,p,ports,image_basis=None):
    T,d=source(T,p);parents=[];E=[]
    for a,X in ports:
        X=Matrix(X);need(type(a)==int and 0<=a<len(T) and X.shape==(d,d) and any(X) and all(x.is_Rational for x in X),'nonzero explicit error matrix')
        parents.append(a);E.append(X)
    need(bool(E),'use nominal route for no errors')
    # Shared image basis, not the sum of individual ranks.
    X=Matrix.hstack(*E);B=X[:,list(X.rref()[1])] if image_basis is None else Matrix(image_basis);r=B.cols
    need(B.rows==d and r>0 and B.rank()==r and all(x.is_Rational for x in B),'shared image basis')
    pivot=B.T.rref()[1];inv=B[list(pivot),:].inv()
    C=tuple(inv*A[list(pivot),:] for A in E)
    need(all(B*D==A for D,A in zip(C,E)),'factorization replay')
    need(Matrix.hstack(*C).rank()==r,'joint image rank')
    return T,d,tuple(parents),tuple(E),B,C


def setup(T,q,p,ports,image_basis=None):
    T,d,parents,E,B,C=factor_errors(T,p,ports,image_basis);q=tuple(map(F,q));need(len(T)==len(q),'rate dimensions')
    r=B.cols;seeds=[flat(eye(d)[i,:]) for i in range(d)]
    def row(v,a):return flat(Matrix(1,d,v)*T[a])
    def col(v,a):return flat(Matrix(1,d,v)*T[a].T)
    def op(v,a):return flat(Matrix(r,d,v)*T[a].T)
    return T,d,parents,E,B,C,q,r,seeds,row,col,op


def project(data,R,L,O,p):
    T,d,parents,E,B,C,q,r,seeds,row,col,op=data
    # Endpoint rows and columns may be chosen independently for the minimum of entries.
    X=[tagged(Matrix(1,d,v)*B,s,(i,w)) for v,s,(i,w) in R]
    Y=[[tagged(D*Matrix(d,1,v),s,(j,i,tuple(reversed(w)))) for v,s,(i,w) in L] for j,D in enumerate(C)]
    H=[[tagged(D*Matrix(r,d,v).T,s,(j,tuple(reversed(w)))) for v,s,(i,w) in O] for j,D in enumerate(C)]
    return X,Y,H


def indices(G,p,n):
    sel=select([(v,s,i) for i,(v,s,t) in enumerate(G)],p,n)
    return [i for v,s,i in sel]


def check_projection(G,idx,p,n):
    need(all(type(i)==int and 0<=i<len(G) for i in idx) and len(set(idx))==len(idx),'projection index')
    B=[G[i] for i in idx];contains=membership(B,p,n)
    need(all(contains(v,s) for v,s,t in G),'projection incomplete')
    return B


def compile_chart(T,q,p,ports):
    z=setup(T,q,p,ports);T,d,parents,E,B,C,q,r,seeds,row,col,op=z
    need(weighted_rates(T,q,p)['admitted'],'nominal family unbounded at requested rates')
    cert={'image_basis':[[str(x) for x in row] for row in B.tolist()], 'rows':orbit(seeds,row,q,p,d),'cols':orbit(seeds,col,q,p,d),
          'operator':orbit([flat(B.T)],op,q,p,d*r)}
    R=check_orbit(seeds,row,q,p,d,cert['rows']);L=check_orbit(seeds,col,q,p,d,cert['cols']);O=check_orbit([flat(B.T)],op,q,p,d*r,cert['operator'])
    X,Y,H=project(z,R,L,O,p)
    cert.update(X=indices(X,p,r),Y=[indices(G,p,r) for G in Y],H=[indices(G,p,r*r) for G in H])
    return cert


class CheckedChart:
    """Retained source-bound return module. Strengths can vary without ambient replay.
    Mathematical authority depends on the checked source and immutable-use convention.
    The Python object is not a cryptographic or hostile-process trust boundary.
    """
    def __init__(self,T,q,p,ports,cert):
        z=setup(T,q,p,ports,cert.get('image_basis'));T,d,parents,E,B,C,q,r,seeds,row,col,op=z
        R=check_orbit(seeds,row,q,p,d,cert['rows']);L=check_orbit(seeds,col,q,p,d,cert['cols']);O=check_orbit([flat(B.T)],op,q,p,d*r,cert['operator'])
        self._bind(z,R,L,O,p,ports,cert)

    def _bind(self,z,R,L,O,p,ports,cert):
        T,d,parents,E,B,C,q,r,seeds,row,col,op=z
        self._ambient=(R,L,O)
        X,Y,H=project(z,R,L,O,p)
        need(len(cert['Y'])==len(cert['H'])==len(E),'projection groups')
        self.X=check_projection(X,cert['X'],p,r)
        self.Y=tuple(check_projection(G,idx,p,r) for G,idx in zip(Y,cert['Y']))
        self.H=tuple(check_projection(G,idx,p,r*r) for G,idx in zip(H,cert['H']))
        self.T,self.q,self.p,self.ports,self.parents,self.E,self.B,self.C,self.d,self.r=T,q,p,ports,parents,E,B,C,d,r
        self.base=min(R,key=lambda z:tagval(z,p));self.nominal_constant=-tagval(self.base,p)
        self.operator_rank=len(O)
        self.cert=cert

    def retarget(self,ports):
        """Reproject checked ambient operators to new errors with the same joint image.
        Refuses different image (including smaller rank); fresh checked source required.
        The returned certificate can be replayed independently without using this cache.
        """
        z=setup(self.T,self.q,self.p,ports,self.B);R,L,O=self._ambient;r=self.r;p=self.p
        X,Y,H=project(z,R,L,O,p)
        cert={k:self.cert[k] for k in ('image_basis','rows','cols','operator')}
        cert.update(X=indices(X,p,r),Y=[indices(G,p,r) for G in Y],H=[indices(G,p,r*r) for G in H])
        obj=CheckedChart.__new__(CheckedChart);obj._bind(z,R,L,O,p,ports,cert)
        return obj

    def scaled(self,M):
        need(len(M)==len(self.E) and all(type(x)==int for x in M),'integer error strengths')
        ell=[F(m)-self.q[a] for m,a in zip(M,self.parents)]
        H=[(v,s+ell[j],t) for j,G in enumerate(self.H) for v,s,t in G]
        Y=[(v,s+ell[j],t) for j,G in enumerate(self.Y) for v,s,t in G]
        return H,Y

    def small(self,M):
        H,Y=self.scaled(M);r=self.r
        return [Matrix(r,r,v) for v,s,t in H],[-s for v,s,t in H],H,Y

    def expand(self,returns):
        return tuple(a for j,w in returns for a in (len(self.T)+j,)+w)

    def actual_matrices(self,M):return self.T+tuple(F(self.p)**m*A for m,A in zip(M,self.E))
    def actual_rates(self):return self.q+tuple(self.q[a] for a in self.parents)

    def query(self,M,attain=True):
        """Exact boundedness; for admitted query, sharp ambient intercept.
        Unbounded decision is exact; spectral acquisition is separate and capped.
        """
        A,q,H,Y=self.small(M);r,p=self.r,self.p
        if A and not weighted_rates(A,q,p)['admitted']:
            return {'status':'UNBOUNDED'}
        # Closure of prefix row module under all return operators. Tag path is actual.
        X=[(v,s,(t,())) for v,s,t in self.X]
        for _ in range(r-1):
            D=X+[(flat(Matrix(1,r,v)*Matrix(r,r,h)),s+t,(pre,ws+(tag,))) for v,s,(pre,ws) in X for h,t,tag in H]
            N=select(D,p,r)
            if [t for v,s,t in N]==[t for v,s,t in X]:break
            X=N
        contains=membership(X,p,r)
        need(all(contains(v,s) for v,s,t in self.X),'prefix missing')
        need(all(contains(flat(Matrix(1,r,v)*Matrix(r,r,h)),s+t) for v,s,_ in X for h,t,tag in H),'reduced closure missing')
        best=-self.nominal_constant;w=self.base[2][1]
        for v,s,(pre,ws) in X:
            for y,t,(j,col,tail) in Y:
                a=sum(i*k for i,k in zip(v,y));z=vp(a,p)
                if z is not None and z+s+t<best:
                    best=z+s+t;w=pre[1]+self.expand(ws)+ (len(self.T)+j,)+tail
        if attain:
            Z=word(self.actual_matrices(M),w);need(val(Z,p)-qcost(self.actual_rates(),w)==best,'sharp witness mismatch')
        return {'status':'BOUNDED','constant':-best,'word':w,'basis':[(pre,ws) for v,s,(pre,ws) in X]}

    def critical(self,M,witness=False,cap=100000):
        """Common valuation gain per error, nominal rates fixed (not per total letter).
        None = all sufficiently high error counts vanish exactly.
        """
        A,q,H,Y=self.small(M)
        if not A:return {'gain':None,'nilpotent':True}
        O=CriticalOracle(A,self.p);v=O.value(q)
        if v is None:return {'gain':None,'nilpotent':True}
        out={'gain':-v,'nilpotent':False}
        if witness:
            rec=critical_word(A,q,self.p,cap);need(check_critical(A,q,self.p,rec),'critical replay')
            w=self.expand([H[i][2] for i in rec['word']]);Z=word(self.actual_matrices(M),w)
            co=Z.charpoly().all_coeffs();rate=min(F(vp(x,self.p),i) for i,x in enumerate(co) if i and x)-qcost(self.actual_rates(),w)
            need(rate==out['gain']*len(rec['word']),'ambient cycle spectral replay')
            out.update(word=w,errors=len(rec['word']),certificate=rec)
        return out

    def count_min(self,M,k,fast=True,at_most=False):
        """Exact min valuation of normalized augmented words with exactly k errors.
        If at_most, include the empty choice and all counts <= k.
        Product span powers use O(log k) module multiplications; bit growth not bounded by log k.
        """
        need(type(k)==int and k>=0,'nonnegative integer count')
        if k==0:return -self.nominal_constant
        H,Y=self.scaled(M);r,p=self.r,self.p
        if at_most:H=H+[tagged(eye(r),0,None)]
        X=[(v,s,None) for v,s,t in self.X]
        def action(X,H):
            return select([(flat(Matrix(1,r,v)*Matrix(r,r,h)),s+t,None) for v,s,_ in X for h,t,_ in H],p,r)
        def compose(A,B):
            return select([(flat(Matrix(r,r,v)*Matrix(r,r,w)),s+t,None) for v,s,_ in A for w,t,_ in B],p,r*r)
        if fast:
            n=k-1;P=select([(v,s,None) for v,s,t in H],p,r*r)
            while n and X:
                if n&1:X=action(X,P)
                n//=2
                if n:P=compose(P,P)
        else:
            for _ in range(k-1):
                X=action(X,H)
                if not X:break
        z=min((vp(a,p)+s+t for v,s,_ in X for y,t,_ in Y if (a:=sum(i*j for i,j in zip(v,y)))),default=None)
        return min(-self.nominal_constant,z) if at_most and z is not None else (-self.nominal_constant if at_most else z)

    def replay_bounded(self,M,record):
        """Independent replay of proposed reduced invariant lattice and attaining ambient word."""
        need(record['status']=='BOUNDED','bounded certificate required');H,Y=self.scaled(M);r,p=self.r,self.p
        Xmap={t:(v,s) for v,s,t in self.X};Hmap={t:(v,s) for v,s,t in H};rows=[]
        def pretag(t):return (t[0],tuple(t[1]))
        for pre,ws in record['basis']:
            pre=pretag(pre);need(pre in Xmap and len(ws)<r,'actual prefix tag');v,s=Xmap[pre]
            for j,w in ws:
                tag=(j,tuple(w));need(tag in Hmap,'actual return tag');h,t=Hmap[tag];v=flat(Matrix(1,r,v)*Matrix(r,r,h));s+=t
            rows.append((v,s,None))
        contains=membership(rows,p,r)
        need(all(contains(v,s) for v,s,t in self.X),'prefix containment')
        need(all(contains(flat(Matrix(1,r,v)*Matrix(r,r,h)),s+t) for v,s,_ in rows for h,t,_ in H),'reduced invariant containment')
        C=F(record['constant']);need(C>=self.nominal_constant,'nominal transient omitted')
        need(all(vp(a,p)+s+t>=-C for v,s,_ in rows for y,t,_ in Y if (a:=sum(i*j for i,j in zip(v,y)))),'detector bound violated')
        w=record['word'];need(all(type(a)==int and 0<=a<len(self.T)+len(self.E) for a in w),'ambient word tag')
        v=val(word(self.actual_matrices(M),w),p);need(v is not None and qcost(self.actual_rates(),w)-v==C,'intercept not attained')
        return True

    def replay_critical(self,M,record):
        A,q,H,Y=self.small(M)
        if record.get('nilpotent'):
            need(record.get('gain') is None,'nilpotent gain must be infinite')
            if not A:return True
            return check_critical(A,q,self.p,{'nilpotent':True,'admitted':True})
        cert=record['certificate'];need(check_critical(A,q,self.p,cert),'port spectral replay')
        w=self.expand([H[i][2] for i in cert['word']]);need(tuple(record['word'])==w and record['errors']==len(cert['word']),'ambient cycle tags')
        Z=word(self.actual_matrices(M),w);co=Z.charpoly().all_coeffs();gain=F(record['gain'])
        rate=min(F(vp(x,self.p),i) for i,x in enumerate(co) if i and x)-qcost(self.actual_rates(),w)
        need(gain==-F(cert['value']) and rate==gain*len(cert['word']),'ambient cycle spectral replay')
        return True

    def actual_variant(self,M,w):
        """An explicit augmented finite witness -> actual independently edited word.
        This does not turn a switching witness into a fixed perturbation witness.
        """
        A=self.actual_matrices(M);s=len(self.T);mats=[A[a] for a in w]
        def prod():
            Z=eye(self.d)
            for V in mats:Z=Z*V
            return Z
        v=val(prod(),self.p);need(v is not None,'nonzero witness');out=[]
        for i,a in enumerate(w):
            if a<s:out.append((a,None));continue
            j=a-s;b=self.parents[j];mats[i]=self.T[b];u=val(prod(),self.p)
            if u is not None and u<=v:out.append((b,None));v=u
            else:
                mats[i]=self.T[b]+A[a];u=val(prod(),self.p)
                need(u is not None and u<=v,'uncertainty branch failed');out.append((b,j));v=u
        return out, qcost(self.q,[a for a,j in out])-v


def operator_power(H,n,r,p):
    """O-module spanned by all length-n products; actual generator basis (tags omitted).
    Shared by trace-probe queries; no polynomial total bit-cost assertion.
    """
    need(type(n)==int and n>=0,'nonnegative power')
    def mul(A,B):
        return select([(flat(Matrix(r,r,v)*Matrix(r,r,w)),s+t,None) for v,s,_ in A for w,t,_ in B],p,r*r)
    A=[tagged(eye(r),0,None)];B=[(v,s,None) for v,s,t in H]
    while n and A:
        if n&1:A=mul(A,B)
        n//=2
        if n:B=mul(B,B)
    return A


class TraceChart:
    """Preserve full endpoint operators, not independently selected row/column pairs.
    Answers exact minima of tr(D X) over augmented products with k>=1 marked errors.
    Nominal-only trace is deliberately not included (would need its own operator chart).
    """
    def __init__(self,chart,detector,cert=None):
        self.chart=chart;D=Matrix(detector);r,d,p=chart.r,chart.d,chart.p
        need(D.shape==(d,d) and all(x.is_Rational for x in D),'rational trace detector')
        self.D=D
        O=chart._ambient[2]
        P=[(Matrix(r,d,v).T,s,tuple(reversed(w))) for v,s,(i,w) in O]
        def step(v,a):return flat(Matrix(r,d,v)*chart.T[a])
        if cert is None:
            cert={'suffix_operators':[orbit([flat(C)],step,chart.q,p,r*d) for C in chart.C]}
            produce=True
        else:produce=False
        need(len(cert['suffix_operators'])==len(chart.C),'suffix operator groups')
        Q=[check_orbit([flat(C)],step,chart.q,p,r*d,tag) for C,tag in zip(chart.C,cert['suffix_operators'])]
        G=[[tagged(Matrix(r,d,v)*D*B,s+t,(u,w)) for B,s,u in P for v,t,(i,w) in L] for L in Q]
        if produce:cert['tests']=[indices(V,p,r*r) for V in G]
        need(len(cert['tests'])==len(G),'trace test groups')
        self.W=tuple(check_projection(V,j,p,r*r) for V,j in zip(G,cert['tests']));self.cert=cert

    def count_min(self,M,k,at_most=False):
        """Min over exactly k marked differences (or 1..k, excluding zero errors)."""
        need(type(k)==int and k>=1,'positive marked count')
        P=self.chart;H,_=P.scaled(M);r,p=P.r,P.p
        if at_most:H=H+[tagged(eye(r),0,None)]
        H=operator_power(H,k-1,r,p)
        ell=[F(m)-P.q[a] for m,a in zip(M,P.parents)]
        return min((vp(z,p)+s+t+ell[j] for v,s,_ in H for j,V in enumerate(self.W) for w,t,_ in V if (z:=sum(v[a*r+b]*w[b*r+a] for a in range(r) for b in range(r)))),default=None)

    def sharp_min(self,M):
        """Sharp marked-error trace minimum if the augmented family is bounded.
        Rank(D) controls the horizon; nominal-only trace excluded.
        """
        if not any(self.D):return None
        need(self.chart.query(M,attain=False)['status']=='BOUNDED','bounded family required for this route')
        return self.count_min(M,self.chart.r*min(self.chart.r,self.D.rank()),True)
