"""Exact certificates for rank-one switching uncertainty. Explicit rational reference.
Historical spectral implementation is imported, not duplicated. Scalar tags are valuations,
not real evaluations of fractional powers. None denotes +infinity only in valuation minima.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'research/spectral_certificates/src'))
from spectral import source, select, vp, F, Matrix, eye, zeros, word, need
from inherited_rr import weighted_rates


def qcost(q,w): return sum((q[i] for i in w),F(0))
def val(x,p):
    return min((vp(a,p) for a in x if a),default=None)
def tags(T,q,seed,cert):
    out=[]
    for i,w in cert:
        need(type(i)==int and 0<=i<len(seed) and all(type(a)==int and 0<=a<len(T) for a in w),'invalid actual tag')
        out.append((tuple(map(F,seed[i]*word(T,w))),-qcost(q,w),(i,tuple(w))))
    return out


def orbit(T,q,p,seed):
    d=T[0].rows
    B=select([(tuple(map(F,x)),F(0),(i,())) for i,x in enumerate(seed)],p,d)
    for _ in range(d-1):
        C=B+[(tuple(map(F,Matrix([v])*A)),s-q[a],(i,w+(a,))) for v,s,(i,w) in B for a,A in enumerate(T)]
        B=select(C,p,d)
    return [(i,list(w)) for _,_,(i,w) in B]


def checked_orbit(T,q,p,seed,cert):
    """Independent exact membership via a rational coordinate solve; checks actual tags,
    seed containment, all extension constraints. A successful chart equals the whole orbit.
    """
    d=T[0].rows; need(len(cert)<=d and all(len(w)<d for i,w in cert),'finite chart size')
    B=tags(T,q,seed,cert)
    if B:
        X=Matrix([v for v,s,t in B]);need(X.rank()==len(B),'dependent chart rows')
    def contains(v,s):
        if not any(v):return True
        if not B:return False
        try: c,params=X.T.gauss_jordan_solve(Matrix(list(v)))
        except ValueError:return False
        return not params.rows and all(not a or vp(a,p)+s-B[j][1]>=0 for j,a in enumerate(c))
    need(all(contains(x,F(0)) for x in seed),'seed not contained')
    need(all(contains(Matrix([v])*A,s-q[a]) for v,s,t in B for a,A in enumerate(T)),'orbit not invariant')
    return B


def minimum(B,p,detector=None):
    best=None
    for v,s,tag in B:
        z=val(v,p) if detector is None else vp((Matrix([v])*detector)[0],p)
        if z is not None and (best is None or z+s<best[0]):best=(F(z)+s,tag)
    return best


def graph(weights):
    """All-zero-source Bellman-Ford. Returns a feasible potential or actual negative
    simple cycle. None entries are absent edges. Synchronous DP preserves path provenance.
    """
    h=len(weights);D=[F(0)]*h;P=[(i,) for i in range(h)]
    for step in range(h):
        N=D[:];R=P[:]
        for j in range(h):
            for k,w in enumerate(weights[j]):
                if w is not None and D[j]+w<N[k]:N[k]=D[j]+w;R[k]=P[j]+(k,)
        if N==D:return {'potential':D}
        if step==h-1:
            k=next(k for k in range(h) if N[k]<D[k]);path=list(R[k])
            # Decompose the improving walk into simple cycles. If all cycles
            # were nonnegative, deleting one would contradict the strict improvement.
            while len(set(path))<len(path):
                seen={}
                for a,j in enumerate(path):
                    if j in seen:
                        b=seen[j];cyc=path[b:a+1];break
                    seen[j]=a
                v=sum(weights[x][y] for x,y in zip(cyc,cyc[1:]))
                if v<0:return {'cycle':cyc,'weight':v}
                path=path[:b]+path[a:]
            raise AssertionError('negative cycle missing')
        D,P=N,R
    return {'potential':D}


def chart_data(T,q,p,errors,cert):
    # errors = (parent letter index, M, nonzero column b, nonzero row c)
    T,d=source(T,p);q=tuple(map(F,q));need(len(q)==len(T),'rate shape')
    es=[]
    for a,M,b,c in errors:
        b=Matrix(b);c=Matrix([c]);need(type(a)==int and 0<=a<len(T) and type(M)==int and b.shape==(d,1) and c.shape==(1,d) and any(b) and any(c) and all(x.is_Rational for x in [*b,*c]),'error schema')
        es.append((a,M,b,c))
    need(len(cert['rows'])==len(es) and len(cert['columns'])==len(es),'chart dimensions')
    base=checked_orbit(T,q,p,[eye(d)[i,:] for i in range(d)],cert['base'])
    R=[checked_orbit(T,q,p,[c],z) for (_,_,b,c),z in zip(es,cert['rows'])]
    TT=tuple(A.T for A in T)
    C=[checked_orbit(TT,q,p,[b.T],z) for (_,_,b,c),z in zip(es,cert['columns'])]
    ell=[F(M)-q[a] for a,M,b,c in es]
    edges=[[minimum(R[j],p,b) for a,M,b,c in es] for j in range(len(es))]
    W=[[None if x is None else ell[j]+x[0] for x in row] for j,row in enumerate(edges)]
    P=[minimum(z,p) for z in C];S=[minimum(z,p) for z in R]
    return T,q,es,base,ell,edges,W,P,S


def produce(T,q,p,errors):
    T,d=source(T,p);q=tuple(map(F,q));need(len(q)==len(T),'rate shape')
    if not weighted_rates(T,q,p)['admitted']:return {'status':'BASE_REJECTED'}
    seed=[eye(d)[i,:] for i in range(d)]
    cert={'base':orbit(T,q,p,seed),'rows':[orbit(T,q,p,[Matrix([c])]) for a,M,b,c in errors],
          'columns':[orbit(tuple(A.T for A in T),q,p,[Matrix(b).T]) for a,M,b,c in errors]}
    return {'certificate':cert,**derive(T,q,p,errors,cert)}


def derive(T,q,p,errors,cert):
    T,q,es,base,ell,edges,W,P,S=chart_data(T,q,p,errors,cert)
    return solve_data(len(T),base,p,ell,edges,W,P,S)


def solve_data(s,base,p,ell,edges,W,P,S):
    h=len(ell)
    g=graph(W)
    if 'cycle' in g:
        cyc=g['cycle'];w=tuple(a for j,k in zip(cyc,cyc[1:]) for a in (s+j,)+edges[j][k][1][1])
        return {'status':'UNBOUNDED','cycle':cyc,'cycle_weight':g['weight'],'word':w,'weights':W}
    # Shortest path with arbitrary first and last vertices (all prefix/suffix minima finite).
    best=minimum(base,p);bestval=best[0];bestword=best[1][1]
    D=[x[0] for x in P];paths=[(j,) for j in range(h)]
    for _ in range(max(0,h-1)):
        N=D[:];R=paths[:]
        for j in range(h):
            for k,w in enumerate(W[j]):
                if w is not None and D[j]+w<N[k]:N[k]=D[j]+w;R[k]=paths[j]+(k,)
        D,paths=N,R
    for k,path in enumerate(paths):
        z=D[k]+ell[k]+S[k][0]
        if z<bestval:
            bestval=z;j=path[0];bestword=tuple(reversed(P[j][1][1]))
            for a,b in zip(path,path[1:]):bestword+=(s+a,)+edges[a][b][1][1]
            bestword+=(s+k,)+S[k][1][1]
    return {'status':'BOUNDED','constant':-bestval,'word':bestword,'potential':g['potential'],'weights':W}


def replay(T,q,p,errors,record):
    """Exact source replay: rechecks actual charts, reconstructs graph and verifies
    potential or cycle and the attaining word. No numerical tolerance.
    BASE_REJECTED is a route refusal, not a replayable graph certificate.
    """
    need(record['status'] in ('BOUNDED','UNBOUNDED'),'no graph certificate')
    z=derive(T,q,p,errors,record['certificate'])
    need(all(canonical(record.get(k))==canonical(v) for k,v in z.items()),'derived record differs')
    T,d=source(T,p);q=tuple(map(F,q));A=T+tuple(F(p)**M*Matrix(b)*Matrix([c]) for a,M,b,c in errors)
    rates=q+tuple(q[a] for a,M,b,c in errors);w=z['word'];X=word(A,w);v=val(X,p)
    if z['status']=='BOUNDED':need(v is not None and qcost(rates,w)-v==z['constant'],'attainment')
    else:
        tr=sum(X[i,i] for i in range(d));need(tr and vp(tr,p)-qcost(rates,w)==z['cycle_weight'],'negative cycle spectral replay')
    return True


def actual_variant(T,q,p,errors,w):
    """Replace augmented error letters by actual edited/nominal variants, without
    decreasing the witnessed normalized violation. O(length) full product evaluations.
    Explicit rational products can be expensive; no log-length evaluation claim.
    """
    T,d=source(T,p);q=tuple(map(F,q));s=len(T)
    E=[F(p)**M*Matrix(b)*Matrix([c]) for a,M,b,c in errors]
    mats=[T[a] if a<s else E[a-s] for a in w]
    def product():
        X=eye(d)
        for A in mats:X=X*A
        return X
    target=val(product(),p);need(target is not None,'nonzero witness required');choices=[]
    for j,a in enumerate(w):
        if a<s:choices.append((a,None));continue
        k=a-s;parent=errors[k][0];mats[j]=T[parent];v=val(product(),p)
        if v is not None and v<=target:choices.append((parent,None));target=v
        else:
            mats[j]=T[parent]+E[k];v=val(product(),p);need(v is not None and v<=target,'ultrametric branch');choices.append((parent,k));target=v
    return choices,product(),qcost(q,[a for a,k in choices])-target


def full_entry(T,q,p,M):
    """Exact all-entry independent switching margin for each parent action."""
    T,d=source(T,p);q=tuple(map(F,q));need(len(M)==len(T)==len(q) and all(type(x)==int for x in M),'integer precision per action')
    z=weighted_rates(T,q,p)
    if not z['admitted']:return {'status':'BASE_REJECTED'}
    C=z['constant'];margins=[F(x)-r-C for x,r in zip(M,q)]
    return {'status':'BOUNDED' if min(margins)>=0 else 'UNBOUNDED','constant':C,'required':[r+C for r in q],'margin':margins,'base_word':tuple(z['attained_word'])}


def uniform_region_transfer(T,U,p,Q):
    T,d=source(T,p);U,e=source(U,p);need(d==e and len(T)==len(U),'edit shape');Q=F(Q)
    m=min((vp(x,p) for A in T for x in A if x),default=0)
    M=min((vp(x,p) for A,B in zip(T,U) for x in B-A if x),default=None)
    R=Q+(d-1)*max(F(0),Q-m)
    return {'transferred':M is None or M>=R,'threshold':R,'edit_order':M,'base_order':m}


def canonical(x):
    if isinstance(x,F):return str(x)
    if isinstance(x,(list,tuple)):return [canonical(v) for v in x]
    if isinstance(x,dict):return {k:canonical(v) for k,v in x.items()}
    return x


class PortChart:
    """Fixed nominal family/rates/ports; query different integer error orders.
    A reusable producer cache, not a trusted persistence boundary. Replay on source
    remains available and checks the full certificate independently.
    """
    def __init__(self,T,q,p,ports):
        self.T,d=source(T,p);self.q=tuple(map(F,q));self.p=p
        self.ports=tuple((a,tuple(b),tuple(c)) for a,b,c in ports)
        errors=[(a,0,b,c) for a,b,c in self.ports]
        z=produce(self.T,self.q,p,errors);need(z['status']!='BASE_REJECTED','nominal family unbounded')
        self.cert=z['certificate'];self.data=chart_data(self.T,self.q,p,errors,self.cert)
    def query(self,M):
        T,q,es,base,_,edges,_,P,S=self.data
        need(len(M)==len(es) and all(type(m)==int for m in M),'error orders')
        ell=[F(m)-q[a] for m,(a,_,b,c) in zip(M,es)]
        W=[[None if x is None else ell[j]+x[0] for x in row] for j,row in enumerate(edges)]
        return {'certificate':self.cert,**solve_data(len(T),base,self.p,ell,edges,W,P,S)}

class CheckedPortChart:
    """Reusable verifier for a fixed source and fixed port geometry. Independent of
    the chart producer; exact chart membership checked once. At each query it
    recomputes the finite graph and verifies the record against the chart theorem.
    Does not expand p**M or the witness word; replay() is the optional raw-product
    cross-check. Treat this object as immutable and reconstruct on source changes.
    """
    def __init__(self,T,q,p,ports,cert):
        from copy import deepcopy
        self.cert=deepcopy(cert);self.p=p
        T,d=source(T,p);q=tuple(map(F,q));self.ports=tuple((a,tuple(b),tuple(c)) for a,b,c in ports)
        self.data=chart_data(T,q,p,[(a,0,b,c) for a,b,c in self.ports],self.cert)
    def check(self,M,record):
        T,q,es,base,_,edges,_,P,S=self.data
        need(len(M)==len(es) and all(type(m)==int for m in M),'error orders')
        need(canonical(record['certificate'])==canonical(self.cert),'changed chart')
        ell=[F(m)-q[a] for m,(a,_,b,c) in zip(M,es)]
        W=[[None if x is None else ell[j]+x[0] for x in row] for j,row in enumerate(edges)]
        z=solve_data(len(T),base,self.p,ell,edges,W,P,S)
        need(all(canonical(record.get(k))==canonical(v) for k,v in z.items()),'cached graph record differs')
        return True

def full_entry_critical(T,q,p,M):
    """Exact critical excess for unrestricted entrywise switching uncertainty.
    Bisection of the sharp membership oracle; no short-word enumeration.
    The complete uncertainty contains diagonal elementary error letters, so the
    critical value is finite even if the nominal family is jointly nilpotent.
    """
    from math import lcm
    T,d=source(T,p);q=tuple(map(F,q));need(len(M)==len(T)==len(q) and all(type(x)==int for x in M),'orders')
    D=lcm(*(r.denominator for r in q));H=D*d
    lo=max(r-m for r,m in zip(q,M))-1
    hi=max([r-m for r,m in zip(q,M)]+[r-val(A,p) for r,A in zip(q,T) if any(A)])
    calls=0
    def admitted(t):
        nonlocal calls
        calls+=1
        return full_entry(T,[r-t for r in q],p,M)['status']=='BOUNDED'
    need(not admitted(lo) and admitted(hi),'critical bracket')
    while hi-lo>=F(1,2*H*H):
        t=(lo+hi)/2
        if admitted(t):hi=t
        else:lo=t
    f=((hi+lo)/2).limit_denominator(H)
    need(lo<f<=hi and admitted(f),'critical reconstruction')
    return {'value':f,'calls':calls,'denominator_bound':H}
