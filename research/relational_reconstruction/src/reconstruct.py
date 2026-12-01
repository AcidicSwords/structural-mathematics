"""Exact integer lattices and permutation aggregation. SymPy is trusted arithmetic."""
from sympy import Matrix,eye,zeros,ZZ,isprime,ilcm
from sympy.matrices.normalforms import hermite_normal_form,smith_normal_form
from fractions import Fraction as F
from functools import reduce
from math import gcd,factorial
from itertools import combinations


def need(ok,msg):
    if not ok:raise ValueError(msg)
def rows(A):return [A[i:i+1,:] for i in range(A.rows)]
def basis(R,d):return hermite_normal_form(Matrix.vstack(*R).T).T if R else zeros(0,d)
def integer(A):return all(x.is_Integer for x in A)
def content(A):return reduce(gcd,(abs(int(x)) for x in A),0)
def vp(n,p):
    n=abs(int(n))
    if not n:return None
    if p==2:return (n&-n).bit_length()-1
    k=0
    while n%p==0:n//=p;k+=1
    return k
def vq(x,p):
    x=F(x);return vp(x.numerator,p)-vp(x.denominator,p) if x else None

def coords(B,X):
    if not B.rows:
        need(X==zeros(X.rows,B.cols),'outside zero module');return zeros(X.rows,0)
    Y=B.T.gauss_jordan_solve(X.T)[0].T
    need(integer(Y) and Y*B==X,'invalid integral coordinates');return Y

def close(R,T,d,m=None):
    B=basis(R+(rows(m*eye(d)) if m is not None else []),d)
    while True:
        C=basis(rows(B)+[v for A in T for v in rows(B*A)],d)
        if C==B:return B
        B=C

def word(T,w,d):
    A=eye(d)
    for a in w:
        need(type(a)==int and 0<=a<len(T),'letter');A=A*T[a]
    return A

class Chart:
    def __init__(self,T,c,b,relations=None):
        T=list(map(Matrix,T));c=Matrix([c]);b=Matrix(b);d=c.cols
        need(d>0 and b.shape==(d,1) and all(A.shape==(d,d) for A in T) and all(integer(A) for A in [*T,c,b]),'integer source schema')
        self.T,self.c,self.b,self.d=T,c,b,d
        self.relations=list(relations) if relations is not None else [((i,j),(j,i)) for i,j in combinations(range(len(T)),2)]
        R=close([c],T,d);Srow=close([b.T],[A.T for A in T],d);S=Srow.T
        K=[coords(Srow,(A*S).T).T for A in T];v=coords(Srow,b.T).T
        B=basis(rows(R*S),S.cols);self.r=B.rows
        self.A=[coords(B,B*C) for C in K];self.u=coords(B,c*S);self.q=B*v
        P=coords(B,R*S)
        need(P*self.q==R*b and coords(R,c)*P==self.u,'source binding')
        for A,C in zip(T,self.A):need(coords(R,R*A)*P==P*C,'transition binding')
        self.D=[word(self.A,a,self.r)-word(self.A,b,self.r) for a,b in self.relations]
        self.O=close([self.q.T],[A.T for A in self.A],self.r).T
        need(close([self.u],self.A,self.r)==eye(self.r) and self.O.rank()==self.r,'minimal chart')
        self.smith=tuple(abs(int(x)) for x in smith_normal_form(self.O,domain=ZZ).diagonal()) if self.r else ()
    def evaluate(self,w):return int((self.u*word(self.A,w,self.r)*self.q)[0])
    def mixed(self,contexts,marks):
        need(len(contexts)==len(marks)+1,'contexts');v=self.c*word(self.T,contexts[0],self.d)
        for i,(a,b) in enumerate(marks):v=v*(word(self.T,a,self.d)-word(self.T,b,self.d))*word(self.T,contexts[i+1],self.d)
        return int((v*self.b)[0])
    def next(self,B,m=None):return close([v for D in self.D for v in rows(B*D)],self.A,self.r,m)
    def layers(self,k):
        B=eye(self.r);L=[B]
        for _ in range(k):B=self.next(B);L.append(B)
        return L
    def profile(self,k):return [(content(B),content(B*self.O)) for B in self.layers(k)]
    def prime_code(self):return content(self.layers(self.r)[-1])
    def rate(self,p):return rate(self.layers(self.r),p,self.smith)
    def degree(self,m):
        need(type(m)==int and m>=1,'modulus');B=eye(self.r);k=0
        while True:
            if content(B*self.O)%m==0:return k-1
            C=self.next(B,m)
            if C==B:return None
            B=C;k+=1
    def witness(self,k,m):
        d=self.d;Ds=[word(self.T,a,d)-word(self.T,b,d) for a,b in self.relations]
        def acquire(seeds):
            B=m*eye(d);ret=[];queue=list(seeds);i=0
            while i<len(queue):
                v,tag=queue[i];i+=1;v=v.applyfunc(lambda x:x%m);C=basis(rows(B)+[v],d)
                if C==B:continue
                B=C;ret.append((v,tag))
                for a,A in enumerate(self.T):queue.append((v*A,tag+(('w',a),)))
            return ret
        E=acquire([(self.c,())])
        for _ in range(k):E=acquire([(v*D,tag+(('d',i),)) for v,tag in E for i,D in enumerate(Ds)])
        for v,tag in E:
            if int((v*self.b)[0])%m:
                ctx=[[]];marks=[]
                for t,i in tag:
                    if t=='w':ctx[-1].append(i)
                    else:marks.append(self.relations[i]);ctx.append([])
                value=self.mixed(ctx,marks);need(value%m!=0,'witness replay')
                return ctx,marks,value
        return None

def scaled_volume(L,q,p):
    """Exact covolume valuation of sum_i p^(-i*q) B_i; symbolic row scales."""
    q=F(q);d=L[0].cols;W=[([F(v) for v in row],-i*q) for i,B in enumerate(L) for row in B.tolist()];total=F(0)
    for j in range(d):
        v,i=min((t+vq(a[j],p),i) for i,(a,t) in enumerate(W) if a[j]);total+=v;a,t=W.pop(i)
        for i,(b,s) in enumerate(W):
            if b[j]:f=b[j]/a[j];W[i]=([x-f*y for x,y in zip(b,a)],s)
    return total

def rate(L,p,smith=()):
    need(type(p)==int and 2<=p<2**64 and isprime(p),'prime below 2^64 required');r=L[0].cols;need(len(L)==r+1 and L[0]==eye(r),'layer schema')
    beta=[vp(content(B),p) for B in L]
    if beta[-1] is None:return {'slope':None,'zero_from':next(i for i,v in enumerate(beta) if v is None),'beta':beta}
    def V(q):return scaled_volume(L[:-1],q,p),scaled_volume(L,q,p)
    def good(q):a,b=V(q);return a==b
    lo=F(0);hi=F(beta[-1]+1);B=r;n=0
    while hi-lo>=F(1,2*B*B):
        mid=(lo+hi)/2;n+=1
        if good(mid):lo=mid
        else:hi=mid
    candidates={F(a,b) for b in range(1,B+1) if F(a:=(lo.numerator*b+lo.denominator-1)//lo.denominator,b)<hi}
    need(len(candidates)==1,'rational reconstruction');mu=candidates.pop()
    nxt=min(F(mu.numerator*b//mu.denominator+1,b) for b in range(1,B+1))
    need(good(mu) and not good(nxt),'boundary replay')
    C=max([F(0)]+[i*mu-v for i,v in enumerate(beta[:-1])]);s=max((vp(x,p) for x in smith),default=0)
    return {'slope':mu,'constant':C,'observation_offset':s,'beta':beta,'queries':n+2,'upper_exclusion':nxt,'at_slope':V(mu),'at_upper':V(nxt)}

class Family:
    def __init__(self,S):
        self.S=list(map(Matrix,S));need(self.S,'nonempty family');self.r=self.S[0].rows
        need(self.r>0 and all(A.shape==(self.r,self.r) and integer(A) for A in self.S),'integer square matrices')
    def layers(self,k):
        B=eye(self.r);L=[B]
        for _ in range(k):B=basis([v for A in self.S for v in rows(B*A)],self.r);L.append(B)
        return L
    def rate(self,p):return rate(self.layers(self.r),p)

def rational_rate(S,p):
    S=list(map(Matrix,S));need(S and all(x.is_Rational for A in S for x in A),'rational matrices');D=1
    for A in S:
        for x in A:D=int(ilcm(D,x.q))
    z=Family([D*A for A in S]).rate(p);z['denominator']=D;z['original_slope']=z['slope']-vp(D,p) if z['slope'] is not None else None;return z

def flat(A):return Matrix(1,A.rows*A.cols,list(A))
def unflat(v,r):return Matrix(r,r,list(v))
def ideal(C,m=None):
    r=C.r;d=r*r;B=basis([flat(D) for D in C.D]+(rows(m*eye(d)) if m is not None else []),d)
    while True:
        B2=basis(rows(B)+[v for row in rows(B) for A in C.A for v in (flat(A*unflat(row,r)),flat(unflat(row,r)*A))],d)
        if B2==B:return B
        B=B2

def fast_degree(C,m):
    need(type(m)==int and m>=1,'modulus');r=C.r;B=eye(r)
    def alive(B):return content(B*C.O)%m!=0
    if not alive(B):return -1,0,0
    def act(B,J):return basis([v for x in rows(J) for v in rows(B*unflat(x,r))]+rows(m*eye(r)),r)
    def sq(J):
        S=[unflat(x,r).applyfunc(lambda x:x%m) for x in rows(J)];return basis([flat(A*D) for A in S if A for D in S if D]+rows(m*eye(r*r)),r*r)
    P=[ideal(C,m)];bound=r*(m.bit_length()-1)
    while 2**(len(P)-1)<bound:P.append(sq(P[-1]))
    if alive(act(B,P[-1])):return None,len(P)-1,1
    k=0
    for i in range(len(P)-2,-1,-1):
        X=act(B,P[i])
        if alive(X):B=X;k+=2**i
    return k,len(P)-1,len(P)

def power_basis(S,k):
    r=S[0].rows;B=[eye(r)]
    for _ in range(k):B=[unflat(v,r) for v in rows(basis([flat(A*C) for A in B for C in S],r*r))]
    return B

def period(family,p,O=None,offset=0,cap=1000):
    """Finite-state repetition certificate. Explicit resource cap, no scalar-only cycle detection."""
    r=family.r;O=eye(r) if O is None else Matrix(O);need(O.rows==r and O.rank()==r and integer(O),'observation')
    need(offset>=max((vp(abs(int(x)),p) for x in smith_normal_form(O,domain=ZZ).diagonal() if x),default=0),'offset')
    z=family.rate(p);mu=z['slope']
    if mu is None:return {'status':'termination','zero_from':z['zero_from']}
    a,b=mu.numerator,mu.denominator;need(a*(r-1)*p.bit_length()<=100000,'scale resource cap')
    L=family.layers(max(b*(r-1),b-1));B=basis([v for i in range(r) for v in rows(p**(a*(r-1-i))*L[b*i])],r)/p**(a*(r-1));I=B.inv();X=B*O
    def vmin(A):return min((vq(x,p) for x in A if x),default=None)
    N=max(1,a*(b-1)//b+offset-vmin(X)+1);need(N*p.bit_length()<=100000,'residue resource cap');m=p**N
    def red(A):
        need(all(int(x.q)%p for x in A),'nonintegral normalized chart')
        return A.applyfunc(lambda x:int(x.p)*pow(int(x.q),-1,m)%m)
    T=[red(B*A*I/p**a) for A in power_basis(family.S,b)];Z=[basis(rows(red(L[j]*I))+rows(m*eye(r)),r) for j in range(b)]
    seen={};V=[]
    for n in range(cap+1):
        key=tuple(tuple(v) for v in Z)
        if key in seen:return {'status':'closed','block':b,'gain':a,'preperiod':seen[key],'period':n-seen[key],'values':V,'precision':N,'repeat':[A.tolist() for A in Z]}
        if n==cap:break
        seen[key]=n;V.append([vmin(A*X) for A in Z]);Z=[basis([v for A in T for v in rows(C*A)]+rows(m*eye(r)),r) for C in Z]
    return {'status':'unresolved','states':cap,'precision':N}

def period_value(z,k):
    need(z['status']=='closed' and k>=0,'closed period');n,j=divmod(k,z['block']);i=n
    if i>=z['preperiod']:i=z['preperiod']+(i-z['preperiod'])%z['period']
    return z['values'][i][j]+n*z['gain']

def straighten(w,K):
    """Normal ordering with marked commutators; valid if K+1 defects vanish."""
    out={}
    def visit(runs,marks):
        runs=[list(x) for x in runs]
        for i,w in enumerate(runs):
            if len(marks)==K:runs[i]=sorted(w);continue
            while True:
                j=next((j for j in range(len(w)-1) if w[j]>w[j+1]),None)
                if j is None:break
                a,b=w[j:j+2];visit(runs[:i]+[w[:j],w[j+2:]]+runs[i+1:],marks[:i]+[(a,b)]+marks[i:]);w[j],w[j+1]=b,a
        key=(tuple(tuple(x) for x in runs),tuple(marks));out[key]=out.get(key,0)+1
    visit([w],[]);return out

def average(T):
    """Exact all-permutation average for scalar-diagonal upper triangular family."""
    T=list(map(Matrix,T));need(T,'nonempty');d=T[0].rows
    need(all(A.shape==(d,d) and all(A[i,i]==A[0,0] for i in range(d)) and all(A[i,j]==0 for i in range(d) for j in range(i)) and all(x.is_Rational for x in A) for A in T),'scalar diagonal upper triangular carrier')
    E=[(i,j) for i in range(d) for j in range(i+1,d) if any(A[i,j] for A in T)];height=[0]*d
    for i,j in E:height[j]=max(height[j],height[i]+1)
    D=max(height);C={():F(1)};updates=0
    for A in T:
        N={}
        def inc(k,v):
            nonlocal updates
            if v:N[k]=N.get(k,F(0))+v;updates+=1
        a=F(A[0,0]);beta=[F(A[i,j]) for i,j in E]
        for key,v in C.items():
            inc(key,a*v)
            if len(key)==D:continue
            for e,w in enumerate(beta):
                if w and all(E[k][0]!=E[e][0] and E[k][1]!=E[e][1] for k in key):inc(tuple(sorted(key+(e,))),v*w)
        C={k:v for k,v in N.items() if v}
    R=zeros(d)
    for k,v in C.items():
        if not k:R+=v*eye(d);continue
        path=[E[e] for e in k]
        if all(path[i][1]==path[i+1][0] for i in range(len(path)-1)):R[path[0][0],path[-1][1]]+=v/factorial(len(k))
    return R,{'updates':updates,'terms':len(C),'degree':D}

def moment(T,c,b,h):
    from sympy import kronecker_product
    need(h>=1,'positive moment order')
    def power(A):
        R=Matrix(A)
        for _ in range(h-1):R=kronecker_product(R,Matrix(A))
        return R
    R,s=average([power(A) for A in T]);return (power([c])*R*power(Matrix(b)))[0],s


def scaled_basis(generators,p,r):
    """Select actual original rows forming a DVR basis of their scaled span.
    Each generator is (unscaled rational row tuple, valuation of scalar, word tag).
    Track original rows; Gaussian elimination changes only scratch copies.
    """
    W=[(list(map(F,g[0])),g[1],i) for i,g in enumerate(generators)];out=[];volume=F(0)
    for j in range(r):
        v,i=min((s+vq(a[j],p),i) for i,(a,s,tag) in enumerate(W) if a[j]);volume+=v
        a,s,tag=W.pop(i);out.append(generators[tag])
        for i,(b,t,tag) in enumerate(W):
            if b[j]:f=b[j]/a[j];W[i]=([x-f*y for x,y in zip(b,a)],t,tag)
    return out,volume

def weighted_rates(T,q,p):
    """Exact membership and sharp intercept for all word-count weighted rates.
    T: explicit rational matrices. q: rational target valuation per action.
    For accepted q, v_p(T_w) >= q.count(w)-constant for ALL words.
    """
    need(type(p)==int and 2<=p<2**64 and isprime(p),'prime below 2^64 required')
    T=list(map(Matrix,T));q=list(map(F,q));need(T and len(T)==len(q),'weighted source schema');r=T[0].rows
    need(r>0 and all(A.shape==(r,r) and all(x.is_Rational for x in A) for A in T),'square rational matrices')
    # rational scratch calculations; each retained basis row remains an actual source word row
    T=[tuple(tuple(F(x) for x in row) for row in A.tolist()) for A in T]
    B=[(tuple(F(i==j) for j in range(r)),F(0),(i,())) for i in range(r)];v=F(0)
    for j in range(1,r+1):
        X=list(B)
        for a,s,(i,w) in B:
            for k,A in enumerate(T):X.append((tuple(sum((a[l]*A[l][h] for l in range(r)),F(0)) for h in range(r)),s-q[k],(i,w+(k,))))
        Bnew,vnew=scaled_basis(X,p,r)
        if vnew==v:
            c=min((s+vq(x,p),i,w) for a,s,(i,w) in B for x in a if x)
            return {'admitted':True,'constant':-c[0],'attained_row':c[1],'attained_word':list(c[2]),'rounds':j,'basis':[(i,list(w),str(s)) for a,s,(i,w) in B],'volume':str(v)}
        B,v=Bnew,vnew
    return {'admitted':False,'rounds':r,'last_volume':str(v),'basis':[(i,list(w),str(s)) for a,s,(i,w) in B]}
