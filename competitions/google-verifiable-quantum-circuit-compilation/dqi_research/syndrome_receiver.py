"""Locator-quotient phase receiver on GF(4096), independent of native circuits.

S[k] = sum_j e[j] * a[j]**(k+1), k=0..69. The caller binds the
primitive generator and mask ordering to the host before use. This module
is an exact classical reference, not a priced reversible implementation.
"""
MODULUS = 0x1053
ORDER = 4095


def carryless(a,b):
    r=0
    while b:
        if b&1: r ^= a
        b >>= 1; a <<= 1
        if a&4096: a ^= MODULUS
    return r


class Field:
    def __init__(self, alpha=2):
        if not 1 <= alpha <= ORDER: raise ValueError('invalid field generator')
        ex,log=[],[-1]*4096; a=1
        for k in range(ORDER):
            if log[a]>=0: raise ValueError('generator is not primitive')
            ex.append(a);log[a]=k;a=carryless(a,alpha)
        if a!=1 or -1 in log[1:]: raise ValueError('invalid field cycle')
        self.ex=ex+ex; self.log=log
    def mul(self,a,b):
        return self.ex[self.log[a]+self.log[b]] if a and b else 0
    def inv(self,a):
        if not a: raise ZeroDivisionError
        return self.ex[ORDER-self.log[a]]
    def trace(self,a):
        t=a
        for _ in range(11): a=self.mul(a,a);t^=a
        assert t in (0,1)
        return t
    def eval(self,p,a):
        y=0
        for c in reversed(p):y=self.mul(y,a)^c
        return y
    def dot(self,a,b):
        if len(a)!=len(b): raise ValueError('dot dimension mismatch')
        r=0
        for x,y in zip(a,b):r^=self.mul(x,y)
        return r
    def mask_duals(self):
        # Trace pairing identifies every 12-bit binary linear functional.
        table=[None]*4096
        for a in range(4096):
            m=sum(self.trace(self.mul(a,1<<k))<<k for k in range(12))
            assert table[m] is None;table[m]=a
        return table
    def dft(self,values,inverse=False):
        """Exact mixed-radix DFT, primitive order 4095; inverse scale is 1."""
        if len(values)!=ORDER: raise ValueError('expected all nonzero points')
        def go(v,step):
            n=len(v)
            if n==1:return v
            p=next(p for p in (3,5,7,13) if n%p==0)
            m=n//p
            sub=[go(v[r::p],step*p) for r in range(p)]
            out=[]
            for k in range(n):
                z=0
                for r in range(p):z ^= self.mul(sub[r][k%m],self.ex[(step*k*r)%ORDER])
                out.append(z)
            return out
        return go(list(values),-1 if inverse else 1)
    def mask_polynomial(self,masks):
        if len(masks)!=ORDER or any(not 0<=x<4096 for x in masks):
            raise ValueError('one 12-bit mask per nonzero point required')
        dual=self.mask_duals()
        return self.dft([self.mul(dual[m],self.inv(self.ex[j])) for j,m in enumerate(masks)],True)


def poly_mul(F,p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):out[i+j]^=F.mul(a,b)
    return out


def remainder(F,p,B):
    if not B or B[-1]!=1:raise ValueError('monic locator required')
    d=len(B)-1
    r=list(p)+[0]*max(0,d-len(p))
    for k in range(len(r)-1,d-1,-1):
        a=r[k]
        if a:
            for j,b in enumerate(B[:-1]):r[k-d+j]^=F.mul(a,b)
    return r[:d]


def covers(F,S,B):
    if len(S)!=70 or not B or B[-1]!=1 or len(B)>36:return False
    d=len(B)-1
    return all(F.dot(B,S[k:k+d+1])==0 for k in range(70-d))


def phase(F,S,B,M):
    if not covers(F,S,B):raise ValueError('locator fails syndrome recurrence')
    r=remainder(F,M,B)
    return F.trace(F.dot(r,S[:len(r)]))


def eliminate(F,rows,n):
    """RREF with pivot list; any extra columns are carried as payload."""
    a=[list(r) for r in rows];pivots=[]
    for j in range(n):
        t=next((i for i in range(len(pivots),len(a)) if a[i][j]),None)
        if t is None:continue
        k=len(pivots);a[k],a[t]=a[t],a[k]
        inv=F.inv(a[k][j]);a[k]=[F.mul(x,inv) for x in a[k]]
        for i,row in enumerate(a):
            if i!=k and row[j]:
                c=row[j];a[i]=[x^F.mul(c,y) for x,y in zip(row,a[k])]
        pivots.append(j)
    return a,pivots


def acquire_locator(F,S):
    """Exact minimal locator on the promised <=35-error syndrome domain.

    Outside that promise recurrence is not a certificate of physical support.
    """
    if len(S)!=70 or any(not 0<=v<4096 for v in S):raise ValueError('invalid syndrome')
    _,p=eliminate(F,[S[k:k+35] for k in range(35)],35)
    w=len(p)
    if not w:B=[1]
    else:
        a,p=eliminate(F,[S[k:k+w+1] for k in range(w)],w)
        if len(p)!=w:raise ValueError('leading Hankel block singular')
        B=[a[k][-1] for k in range(w)]+[1]
    if not covers(F,S,B):raise ValueError('syndrome recurrence failed')
    return B
