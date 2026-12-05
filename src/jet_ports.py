"""Exact moving derivative ports over F_p[z]/(z^J).
No full Boolean lift. The input is a supplied local interpolation design;
this is not an algorithm for discovering designs or a general SAT solver.
"""
from math import comb, isqrt

class Jets:
    def __init__(self,p,J):
        if J<1 or p<2 or any(p%d==0 for d in range(2,isqrt(p)+1)):
            raise ValueError('prime field and positive jet precision required')
        self.p,self.J=p,J
        self.zero=(0,)*J; self.one=(1,)+(0,)*(J-1)
    def c(self,a): return (a%self.p,)+(0,)*(self.J-1)
    def z(self,w): return tuple(int(i==w) for i in range(self.J))
    def add(self,a,b): return tuple((x+y)%self.p for x,y in zip(a,b))
    def neg(self,a): return tuple(-x%self.p for x in a)
    def scale(self,a,c): return tuple(x*c%self.p for x in a)
    def mul(self,a,b):
        out=[0]*self.J
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b[:self.J-i]):
                    if y: out[i+j]=(out[i+j]+x*y)%self.p
        return tuple(out)
    def val(self,a): return next((i for i,x in enumerate(a) if x),self.J)
    def shift_down(self,a,w):
        if any(a[:w]): raise ValueError('nondivisible jet')
        return a[w:]+(0,)*w
    def inv(self,a):
        k=pow(a[0],-1,self.p);b=[k]
        for i in range(1,self.J):b.append(-k*sum(a[j]*b[i-j] for j in range(1,i+1))%self.p)
        return tuple(b)
    def mm(self,A,B):
        return [[self.sum(self.mul(x,y) for x,y in zip(row,col)) for col in zip(*B)] for row in A]
    def sum(self,vs):
        a=self.zero
        for b in vs:a=self.add(a,b)
        return a
    def eye(self,n):return [[self.c(int(i==j)) for j in range(n)] for i in range(n)]

def smith_ports(D,R):
    """Return weights, L_scaled, B with D=L_scaled B mod z^J.
    Column i of L_scaled is divisible by z^weights[i].
    Full square frame tracking is used for this reference algorithm.
    """
    m,n=len(D),len(D[0]);C=[list(row) for row in D];L=R.eye(m);B=R.eye(n);weights=[]
    for k in range(min(m,n)):
        w,i,j=min((R.val(C[i][j]),i,j) for i in range(k,m) for j in range(k,n))
        if w==R.J:break
        C[k],C[i]=C[i],C[k]
        for row in L:row[k],row[i]=row[i],row[k]
        for row in C:row[k],row[j]=row[j],row[k]
        B[k],B[j]=B[j],B[k]
        u=R.shift_down(C[k][k],w);ui=R.inv(u)
        C[k]=[R.mul(ui,a) for a in C[k]]
        for row in L:row[k]=R.mul(row[k],u)
        for i in range(k+1,m):
            f=R.shift_down(C[i][k],w)
            C[i]=[R.add(a,R.neg(R.mul(f,b))) for a,b in zip(C[i],C[k])]
            for row in L:row[k]=R.add(row[k],R.mul(row[i],f))
        for j in range(k+1,n):
            f=R.shift_down(C[k][j],w)
            for row in C:row[j]=R.add(row[j],R.neg(R.mul(row[k],f)))
            B[k]=[R.add(a,R.mul(f,b)) for a,b in zip(B[k],B[j])]
        weights.append(w)
    assert all(C[i][j]==(R.z(weights[i]) if i==j and i<len(weights) else R.zero) for i in range(m) for j in range(n))
    r=len(weights);L=[row[:r] for row in L];B=B[:r]
    scaled=[[R.mul(a,R.z(w)) for a,w in zip(row,weights)] for row in L]
    reconstructed=R.mm(scaled,B) if r else [[R.zero]*n for _ in range(m)]
    assert reconstructed==D
    return tuple(weights),scaled,B

def indices(weights,J):
    if any(w<1 for w in weights):raise ValueError('positive derivative grades required')
    def go(i,left,head):
        if i==len(weights):yield tuple(head);return
        for x in range(left//weights[i]+1):
            yield from go(i+1,left-x*weights[i],head+[x])
    return list(go(0,J-1,[]))

def degree(a,w):return sum(x*y for x,y in zip(a,w))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def insert(D,k,v,R):
    if any(v):
        u=R.add(D.get(k,R.zero),v)
        if any(u):D[k]=u
        else:D.pop(k,None)

def polymul(A,B,weights,R):
    C={}
    for a,x in A.items():
        for b,y in B.items():
            c=plus(a,b)
            if degree(c,weights)<R.J:insert(C,c,R.mul(x,y),R)
    return C

def evaluate(poly,point,R):
    out=R.zero
    for a,v in poly.items():
        for x,k in zip(point,a):
            for _ in range(k):v=R.mul(v,x)
        out=R.add(out,v)
    return out

def contract(local,weights,R):
    """Each group yields (local polynomial F_g(z,Y), local port contribution).
    Group states may already be conditioned on a fixed base measurement.
    Coefficient of Y^a must be divisible by z^(weights dot a). The port
    contribution is an arbitrary vector of jets; shared Y is their SUM.
    Return sum over all combinations of groups after substituting that sum.
    Uses multinomial convolution, never factorial inverses.
    """
    I=indices(weights,R.J);zero=(0,)*len(weights)
    total={(zero,zero):R.one}
    for group in local:
        table={}
        for F,x in group:
            if len(x)!=len(weights):raise ValueError('port dimension')
            if any(len(a)!=len(weights) or any(k<0 for k in a) or R.val(v)<degree(a,weights) for a,v in F.items()):raise ValueError('invalid graded coefficient')
            for b in I:
                m=R.one
                for t,k in zip(x,b):
                    for _ in range(k):m=R.mul(m,t)
                for a,v in F.items():
                    if degree(a,weights)<R.J:insert(table,(a,b),R.mul(v,m),R)
        nxt={}
        for (a,b),v in total.items():
            for (c,d),u in table.items():
                ac,bd=plus(a,c),plus(b,d)
                if degree(ac,weights)>=R.J or degree(bd,weights)>=R.J:continue
                coef=1
                for i,j in zip(b,d):coef=coef*comb(i+j,i)%R.p
                insert(nxt,(ac,bd),R.scale(R.mul(v,u),coef),R)
        total=nxt
    return R.sum(v for (a,b),v in total.items() if a==b)
