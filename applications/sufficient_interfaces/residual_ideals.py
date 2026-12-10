"""Source-certified recurrence filtering over Z/N; exact reference implementation.

No acquisition/factoring routine takes a factorization of N. The primitive
polynomial Euclid-or-factor algorithm is established dynamic evaluation; the
integration here retains source recurrence, residual vectors, and Bezout
receipts. This is not a claimed general fast integer factoring algorithm.
"""
from dataclasses import dataclass
from hashlib import sha256
from math import gcd, lcm
import json


def trim(p, N):
    p = [int(x) % N for x in p]
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def add(p, q, N):
    return trim([ (p[i] if i < len(p) else 0) +
                  (q[i] if i < len(q) else 0)
                  for i in range(max(len(p), len(q))) ], N)


def scale(p, a, N):
    return trim([a*x for x in p], N)


def sub(p, q, N):
    return add(p, scale(q, -1, N), N)


def mul(p, q, N):
    if not p or not q:
        return ()
    r = [0] * (len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            r[i+j] = (r[i+j] + a*b) % N
    return trim(r, N)


def divrem_unit(a, b, N):
    """The caller supplies a divisor with unit leading coefficient."""
    a, b = list(trim(a, N)), trim(b, N)
    if not b or gcd(b[-1], N) != 1:
        raise ValueError('Divisor leading coefficient must be a unit')
    inv = pow(b[-1], -1, N)
    q = [0] * max(0, len(a)-len(b)+1)
    while a and len(a) >= len(b):
        j = len(a)-len(b)
        c = a[-1] * inv % N
        q[j] = c
        for i,x in enumerate(b):
            a[i+j] = (a[i+j]-c*x) % N
        while a and a[-1] == 0:
            a.pop()
    return trim(q,N), tuple(a)


def bezout_gcd_or_factor(a, b, N):
    """Either a proper factor or a regular monic polynomial gcd plus Bezout.

    A nonzero nonunit leading coefficient is returned with a literal Bezout
    representation by the input polynomials. If no such coefficient occurs,
    the returned monic g divides both inputs and is their Bezout combination.
    These identities are valid over Z/N, including non-squarefree N.
    """
    if N < 2:
        raise ValueError('Require modulus >= 2')
    original = (trim(a,N), trim(b,N))
    a,b = original
    sa,ta,sb,tb = (1,),(),(),(1,)
    trace = []
    while b:
        d = gcd(b[-1],N)
        trace.append({'degree':len(b)-1, 'leading':b[-1], 'leading_gcd':d})
        if d != 1:
            assert 1 < d < N
            return {'kind':'factor','factor':d,'cofactor':N//d,
                    'polynomial':list(b),'bezout_a':list(sb),'bezout_b':list(tb),
                    'trace':trace,'inputs':[list(x) for x in original]}
        q,r = divrem_unit(a,b,N)
        sr = sub(sa,mul(q,sb,N),N)
        tr = sub(ta,mul(q,tb,N),N)
        a,b,sa,sb,ta,tb = b,r,sb,sr,tb,tr
    if not a:
        return {'kind':'gcd','gcd':[], 'bezout_a':[], 'bezout_b':[],
                'quotient_a':[], 'quotient_b':[], 'trace':trace,
                'inputs':[list(x) for x in original]}
    d = gcd(a[-1],N)
    if d != 1:
        assert 1 < d < N
        return {'kind':'factor','factor':d,'cofactor':N//d,
                'polynomial':list(a),'bezout_a':list(sa),'bezout_b':list(ta),
                'trace':trace,'inputs':[list(x) for x in original]}
    inv = pow(a[-1],-1,N)
    g,s,t = scale(a,inv,N),scale(sa,inv,N),scale(ta,inv,N)
    qa,ra = divrem_unit(original[0],g,N)
    qb,rb = divrem_unit(original[1],g,N)
    assert not ra and not rb
    return {'kind':'gcd','gcd':list(g),'bezout_a':list(s),'bezout_b':list(t),
            'quotient_a':list(qa),'quotient_b':list(qb),'trace':trace,
            'inputs':[list(x) for x in original]}


def replay_gcd_receipt(N, receipt):
    a,b = map(tuple,receipt['inputs'])
    s,t = tuple(receipt['bezout_a']),tuple(receipt['bezout_b'])
    lhs = add(mul(s,a,N),mul(t,b,N),N)
    if receipt['kind'] == 'factor':
        p = tuple(receipt['polynomial'])
        d = receipt['factor']
        assert lhs == p and p
        assert gcd(p[-1],N) == d and 1 < d < N and N%d == 0
    else:
        g = tuple(receipt['gcd'])
        assert lhs == g
        if g:
            assert g[-1] == 1
            assert mul(g,receipt['quotient_a'],N) == a
            assert mul(g,receipt['quotient_b'],N) == b
    return True


def pow_remainder(base, exponent, mu, N):
    """Exponentiation by squaring in (Z/N)[x]/(monic mu), no inversion."""
    mu = trim(mu,N)
    if not mu or mu[-1] != 1 or exponent < 0:
        raise ValueError('Require monic modulus and nonnegative exponent')
    counts = {'products':0,'squarings':0,'exponent_bits':exponent.bit_length()}
    def product(a,b):
        counts['products'] += 1
        return divrem_unit(mul(a,b,N),mu,N)[1]
    result = divrem_unit((1,),mu,N)[1]
    base = divrem_unit(base,mu,N)[1]
    k = exponent
    while k:
        if k & 1:
            result = product(result,base)
        k >>= 1
        if k:
            base = product(base,base)
            counts['squarings'] += 1
    return result,counts


def matvec(A,v,N):
    return tuple(sum(a*b for a,b in zip(row,v)) % N for row in A)


def dot(a,b,N):
    return sum(x*y for x,y in zip(a,b)) % N


def bareiss_det(A):
    """Exact determinant of an integer matrix (not modular division)."""
    a = [list(map(int,row)) for row in A]
    n = len(a)
    if not n:
        return 1
    sign,old = 1,1
    for k in range(n-1):
        p = next((j for j in range(k,n) if a[j][k]),None)
        if p is None:
            return 0
        if p != k:
            a[p],a[k] = a[k],a[p]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                numerator = a[i][j]*pivot-a[i][k]*a[k][j]
                assert numerator % old == 0
                a[i][j] = numerator//old
        old = pivot
        for i in range(k+1,n):
            a[i][k] = 0
    return sign*a[-1][-1]


@dataclass(frozen=True)
class ModularSource:
    N: int
    A: tuple
    q: tuple
    v: tuple

    @staticmethod
    def from_data(N,A,q,v):
        d = len(v)
        if N < 2 or d < 1 or len(A) != d or len(q) != d or any(len(row)!=d for row in A):
            raise ValueError('Invalid finite source')
        return ModularSource(N, tuple(tuple(x%N for x in row) for row in A),
                             tuple(x%N for x in q),tuple(x%N for x in v))

    def observations(self,count,v=None):
        v = self.v if v is None else tuple(v)
        out = []
        for _ in range(count):
            out.append(dot(self.q,v,self.N))
            v = matvec(self.A,v,self.N)
        return tuple(out)

    def polynomial_vector(self,p):
        out = (0,)*len(self.v)
        for c in reversed(p):
            out = tuple((a+c*b)%self.N for a,b in zip(matvec(self.A,out,self.N),self.v))
        return out

    def binding(self):
        return sha256(json.dumps([self.N,self.A,self.q,self.v],separators=(',',':')).encode()).hexdigest()

    def certify(self,mu):
        """D residuals suffice by Cayley-Hamilton over a commutative ring.

        A unit Hankel determinant additionally certifies the free observable
        cyclic module, which is needed for minimality over a composite ring.
        """
        mu = trim(mu,self.N)
        if not mu or mu[-1] != 1:
            raise ValueError('Require monic polynomial')
        d,r = len(self.v),len(mu)-1
        w = self.polynomial_vector(mu)
        residual = self.observations(d,w)
        if any(residual):
            return {'accepted':False,'source':self.binding(),'residuals':list(residual)}
        h = self.observations(max(1,2*r-1))
        H = [[h[i+j] for j in range(r)] for i in range(r)]
        det = bareiss_det(H)
        return {'accepted':True,'source':self.binding(),'dimension':d,
                'mu':list(mu),'residuals':list(residual),'hankel':H,
                'hankel_determinant_mod_N':det%self.N,
                'hankel_determinant_gcd':gcd(det,self.N),
                'free_observable_certificate':gcd(det,self.N)==1}


def gcd_list(values,N):
    d = N
    for x in values:
        d = gcd(d,x)
    return d


def source_filter(source,mu,exponent):
    """Acquire the residual of x**exponent-1 from a certified source."""
    N = source.N
    mu = trim(mu,N)
    cert = source.certify(mu)
    if not cert['accepted']:
        raise ValueError('The proposed recurrence failed its source certificate')
    r = len(mu)-1
    p,counts = pow_remainder((0,1),exponent,mu,N)
    c = sub(p,(1,),N)
    cp = list(c)+(r-len(c))*[0]
    e = matvec(cert['hankel'],cp,N)
    # Independent source-vector reconstruction checks the pairing, not a fit.
    w = source.polynomial_vector(c)
    assert e == source.observations(r,w)
    result = bezout_gcd_or_factor(mu,c,N)
    replay_gcd_receipt(N,result)
    out = {'source_certificate':cert,'exponent':exponent,'filter_remainder':cp,
           'residual_window':list(e),'coefficient_ideal_gcd':gcd_list(cp,N),
           'response_ideal_gcd':gcd_list(e,N),'power_cost':counts,
           'polynomial_acquisition':result}
    if result['kind']=='gcd' and cert['free_observable_certificate']:
        nu = tuple(result['quotient_a'])
        # Verify the transmitted recurrence again on the actual filtered source.
        residual_source = ModularSource.from_data(N,source.A,source.q,w)
        residual_cert = residual_source.certify(nu)
        assert residual_cert['accepted']
        out['exact_residual_annihilator'] = list(nu)
        out['residual_source_certificate'] = residual_cert
    return out


def pell_source(N):
    return ModularSource.from_data(N,[[3,4],[2,3]],[1,0],[1,0])


def factor_pell_scan(N,max_B=50):
    """Known small source, unknown factorization, explicit smoothness budget."""
    if N%2 == 0:
        return {'kind':'factor','factor':2,'cofactor':N//2,'method':'even'}
    source = pell_source(N)
    mu = (1,-6,1)
    M,last = 1,0
    attempts = []
    for B in range(2,max_B+1):
        M = lcm(M,B)
        if M == last:
            continue
        last = M
        receipt = source_filter(source,mu,M)
        item = {'B':B,'M':M,'response_gcd':receipt['response_ideal_gcd'],
                'filter_remainder':receipt['filter_remainder'],
                'euclid_kind':receipt['polynomial_acquisition']['kind']}
        attempts.append(item)
        d = receipt['response_ideal_gcd']
        if 1 < d < N:
            return {'kind':'factor','factor':d,'cofactor':N//d,
                    'method':'whole residual ideal','attempts':attempts,'receipt':receipt}
        result = receipt['polynomial_acquisition']
        if result['kind']=='factor':
            return {'kind':'factor','factor':result['factor'],'cofactor':result['cofactor'],
                    'method':'polynomial regularity obstruction','attempts':attempts,'receipt':receipt}
        if d == N:
            return {'kind':'saturated','attempts':attempts,
                    'reason':'This filter vanishes in every local component; later multiples also vanish.'}
    return {'kind':'budget_exhausted','attempts':attempts}


def cayley_source(N,t,D=2):
    """Source acquisition takes only N,t,D; reports denominator/rank factors."""
    den = (t*t-D)%N
    d = gcd(den,N)
    if 1 < d < N:
        return {'factor':d,'method':'Cayley denominator'}
    if d == N:
        return {'invalid':'zero Cayley denominator'}
    a,b = (t*t+D)*pow(den,-1,N)%N,2*t*pow(den,-1,N)%N
    d = gcd(b,N)
    if 1 < d < N:
        return {'factor':d,'method':'Cayley coefficient'}
    if d == N:
        return {'invalid':'scalar Cayley source'}
    return ModularSource.from_data(N,[[a,D*b],[b,a]],[1,0],[1,0])


def factor_cayley_trials(N,seeds,max_B=30,D=2):
    attempts=[]
    for t in seeds:
        source=cayley_source(N,t,D)
        if isinstance(source,dict):
            attempts.append({'seed':t,**source})
            if 'factor' in source:
                return {'kind':'factor','factor':source['factor'],'cofactor':N//source['factor'],
                        'method':source['method'],'attempts':attempts}
            continue
        a=source.A[0][0]
        mu=(1,-2*a,1)
        M,last=1,0
        for B in range(2,max_B+1):
            M=lcm(M,B)
            if M == last:
                continue
            last=M
            receipt=source_filter(source,mu,M)
            result=receipt['polynomial_acquisition']
            d=receipt['response_ideal_gcd']
            item={'seed':t,'B':B,'M':M,'response_gcd':d,'euclid_kind':result['kind']}
            attempts.append(item)
            if 1<d<N or result['kind']=='factor':
                factor=d if 1<d<N else result['factor']
                return {'kind':'factor','factor':factor,'cofactor':N//factor,
                        'method':'Cayley residual interface','attempts':attempts,'receipt':receipt}
            if d==N:
                break
    return {'kind':'budget_exhausted','attempts':attempts}


def filtered_hankel(H,mu,c,N):
    """Returns H M_c, where M_c is multiplication modulo the monic mu."""
    r=len(mu)-1
    columns=[]
    c=trim(c,N)
    for _ in range(r):
        columns.append(matvec(H,list(c)+[0]*(r-len(c)),N))
        c=divrem_unit((0,)+c,mu,N)[1]
    return [list(row) for row in zip(*columns)]


def family_filter(source,mu,filters):
    """Joint source-tagged filters; accepts already reduced or dense filters.

    The result is a factor or a global regular generator with a Bezout
    combination of mu and the reduced filters. Expressions are always checked
    on the reduced inputs. When H is invertible, the joint annihilator is
    principal and generated by the returned monic quotient.
    """
    N=source.N
    mu=trim(mu,N)
    cert=source.certify(mu)
    if not cert['accepted']:
        raise ValueError('Source recurrence is not certified')
    cs=[divrem_unit(c,mu,N)[1] for c in filters]
    if not cs:
        raise ValueError('Require at least one filter')
    blocks=[filtered_hankel(cert['hankel'],mu,c,N) for c in cs]
    joint=[sum((block[i] for block in blocks),[]) for i in range(len(mu)-1)]
    out={'source_certificate':cert,'reduced_filters':[list(c) for c in cs],
         'joint_hankel':joint,'steps':[]}
    current=mu
    weights=[(1,)]
    inputs=[mu]+cs
    for i,c in enumerate(cs):
        step=bezout_gcd_or_factor(current,c,N)
        replay_gcd_receipt(N,step)
        out['steps'].append(step)
        weights=[mul(step['bezout_a'],w,N) for w in weights]+[tuple(step['bezout_b'])]
        target=()
        for a,b in zip(inputs,weights):
            target=add(target,mul(a,b,N),N)
        if step['kind']=='factor':
            assert target==tuple(step['polynomial'])
            out.update(kind='factor',factor=step['factor'],cofactor=step['cofactor'],
                       witness=list(target),weights=[list(w) for w in weights])
            return out
        current=tuple(step['gcd'])
        assert target==current
    assert all(not divrem_unit(c,current,N)[1] for c in inputs)
    out.update(kind='regular',generator=list(current),weights=[list(w) for w in weights])
    if cert['free_observable_certificate']:
        nu=divrem_unit(mu,current,N)[0]
        out['exact_common_annihilator']=list(nu)
        for c in cs:
            w=source.polynomial_vector(c)
            residual_source=ModularSource.from_data(N,source.A,source.q,w)
            assert residual_source.certify(nu)['accepted']
    return out


def focus_scan(source,mu,filters):
    """Deterministic scalar-mixture schedule. No factorization supplied.

    Guaranteed to split if the joint rank differs at two hidden primes and H
    is a unit pairing. Not complete for all prime-power torsion obstructions.
    """
    N=source.N
    mu=trim(mu,N)
    cert=source.certify(mu)
    if not cert.get('free_observable_certificate'):
        raise ValueError('Need a certified unit source pairing')
    if not filters:
        raise ValueError('Need at least one filter')
    cs=[divrem_unit(c,mu,N)[1] for c in filters]
    T=(len(mu)-1)*(len(cs)-1)
    for t in range(2,min(T+1,N)):
        d=gcd(t,N)
        if 1<d<N:
            return {'kind':'factor','factor':d,'method':'small divisor','t':t,'maximum_t':T}
    attempts=[]
    for t in range(T+1):
        c=()
        for a in reversed(cs):
            c=add(scale(c,t,N),a,N)
        block=filtered_hankel(cert['hankel'],mu,c,N)
        det=bareiss_det(block)%N
        attempts.append({'t':t,'remainder':list(c),'det':det,'det_gcd':gcd(det,N)})
        if 1<gcd(det,N)<N:
            return {'kind':'factor','factor':gcd(det,N),'method':'focused determinant',
                    't':t,'maximum_t':T,'attempts':attempts}
        result=bezout_gcd_or_factor(mu,c,N)
        replay_gcd_receipt(N,result)
        if result['kind']=='factor':
            return {'kind':'factor','factor':result['factor'],'method':'focused Euclid',
                    't':t,'maximum_t':T,'attempts':attempts,'euclid':result}
    return {'kind':'no split','maximum_t':T,'attempts':attempts}
