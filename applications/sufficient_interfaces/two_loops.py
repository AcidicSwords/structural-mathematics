"""Exact source and interval certificate for two SU(2) loops (Std Python)."""
from math import isqrt, lcm
from pathlib import Path
import hashlib, json
from fractions import Fraction as F
from math import factorial as fac

def T(s):
    m, n, l = s
    return m * (m + 2) + n * (n + 2)

def h(m, l):
    return F(fac(m + l + 1), fac(m - l) * (m + 1) * fac(l) ** 2)

def gram(s):
    m, n, l = s
    return h(m, l) * h(n, l) / (2 * l + 1)

def x(m, l):
    yield (m + 1, F(m - l + 1, m + 1))
    if m > l:
        yield (m - 1, F(m + l + 1, m + 1))

def raise_l(m, l):
    yield (m + 1, F(l + 1, m + 1))
    if m >= l + 2:
        yield (m - 1, -F(l + 1, m + 1))

def lower_l(m, l):
    for j in [m - 1, m + 1]:
        yield (j, dict(raise_l(j, l - 1))[m] * h(m, l) / h(j, l - 1))

def moves(s, b=10, g=10):
    m, n, l = s
    yield (s, T(s) + 4 * b + 2 * g)
    for j, a in x(m, l):
        yield ((j, n, l), -b * a)
    for k, c in x(n, l):
        yield ((m, k, l), -b * c)
    for j, a in x(m, l):
        for k, c in x(n, l):
            yield ((j, k, l), -g * a * c / 2)
    for j, a in raise_l(m, l):
        for k, c in raise_l(n, l):
            yield ((j, k, l + 1), -g * a * c * F(l + 1, 2 * (2 * l + 1)))
    if l:
        for j, a in lower_l(m, l):
            for k, c in lower_l(n, l):
                yield ((j, k, l - 1), -g * a * c * F(l, 2 * (2 * l + 1)))

def sets(K):
    p = [(m, n, l) for m in range(isqrt(K) + 1) for n in range(isqrt(K) + 1) for l in range(min(m, n) + 1) if T((m, n, l)) < K]
    q = sorted({j for s in p for j, _ in moves(s)} - set(p))
    return (p, q)

# Fixed integer trial coefficients in index order m >= n.
TRIALS = [
    (0, 4, 11,
     [-298452, -365295, -448775, -12069, -245755, -303712, -8207, -207495, -5628, -208, -109907, -136892, -3715, -94703, -2576, -96, -43947, -1196, -45, -2, -35233, -44297, -1206, -31109, -847, -32, -14722, -400, -15, -1, -5029, -136, -5, 0, 0, -8471, -10763, -293, -7682, -209, -8, -3702, -100, -4, 0, -1235, -33, -1, 0, 0, -1576, -2017, -55, -1439, -39, -1, -681, -18, -1, 0, -226, -273, -7]),
    (4, 10, 11,
     [-255136, -328914, -428185, -28216, -239806, -317088, -20638, -240728, -15391, -1423, -118792, -160338, -10259, -125768, -7848, -713, -68561, -4137, -368, -48, -42837, -59254, -3711, -48307, -2925, -260, -27654, -1601, -139, -18, -11691, -641, -54, -7, -1, -11696, -16622, -1015, -14126, -826, -71, -8449, -466, -39, -5, -3605, -186, -15, -2, 0, -2476, -3582, -211, -3126, -175, -15, -1888, -100, -8, -1, -401, -552, -31]),
    (10, 20, 11,
     [-216162, -290723, -397145, -38049, -226564, -317274, -29700, -263582, -23860, -3257, -122325, -176957, -16064, -154644, -13399, -1770, -96685, -7892, -1002, -196, -48762, -73302, -6414, -67890, -5585, -709, -45567, -3474, -421, -79, -22732, -1589, -182, -32, -9, -14825, -23243, -1950, -22894, -1780, -217, -16211, -1146, -132, -23, -8451, -542, -58, -10, -2, -3492, -5576, -443, -5778, -422, -49, -4263, -283, -31, -5, -617, -959, -73]),
    (10, 10, 12,
     [-237626, -312384, -415748, -33200, -234833, -318734, -25008, -252100, -19288, -2178, -120998, -168527, -12913, -138835, -10272, -1131, -80562, -5694, -608, -98, -45671, -65594, -4883, -56670, -4027, -430, -34890, -2336, -241, -37, -15940, -995, -98, -15, -3, -13099, -19457, -1400, -17684, -1201, -124, -11446, -721, -71, -11, -5352, -310, -29, -4, -1, -2913, -4411, -304, -4161, -268, -27, -2754, -164, -16, -2, -491, -714, -47])
]


def positive(C):
    """Positive leading principal minors by symmetric fraction-free elimination."""
    L=lcm(*(x.denominator for row in C for x in row))
    a=[[int(v*L) for v in row] for row in C]
    n=len(a)
    prev=1
    trace=hashlib.sha256()
    for k in range(n):
        piv=a[k][k]
        if piv<=0: raise ValueError(('nonpositive pivot',k,piv))
        trace.update((hex(piv)+';').encode())
        for i in range(k+1,n):
            for j in range(i,n):
                z,r=divmod(piv*a[i][j]-a[k][i]*a[k][j],prev)
                if r: raise ArithmeticError('nonexact division')
                a[i][j]=z
        prev=piv
    return {'positive_pivots':n,'scale':L,'minors_sha256':trace.hexdigest()}

def check(g,k,v0,delta):
    p,q=sets(k)
    pos={s:i for i,s in enumerate(p)}
    g0=[gram(s) for s in p]
    n=len(p)
    a=[[F(0)]*n for _ in p]
    b={u:{} for u in q}
    for i,s in enumerate(p):
        for u,r in moves(s,10,g):
            if u in pos: a[pos[u]][i]+=gram(u)*r
            else: b[u][i]=b[u].get(i,0)+r
    if a!=list(map(list,zip(*a))): raise ValueError('Gram symmetry')
    def sw(s):return s[1],s[0],s[2]
    first=[s for s in p if s[0]>=s[1]]
    coeff=dict(zip(first,v0,strict=True))
    v=[coeff[s if s in coeff else sw(s)] for s in p]
    w=[r*x for r,x in zip(g0,v)]
    norm=sum(x*y for x,y in zip(v,w))
    rq=sum(v[i]*v[j]*a[i][j] for i in range(n) for j in range(n))/norm
    E=F((rq*100).__floor__()+1,100)+delta
    if not rq+delta<E<k:raise ValueError('invalid energy')
    for i in range(n):a[i][i]-=E*g0[i]
    for u,vec in b.items():
        c=gram(u)/(k-E)
        for i,ri in vec.items():
            for j,rj in vec.items():a[i][j]-=c*ri*rj
    for i in range(n):
        for j in range(n): a[i][j]+=F(w[i]*w[j],10**9)
    if any(a[pos[sw(s)]][pos[sw(t)]]!=a[i][j]
           for i,s in enumerate(p) for j,t in enumerate(p)):
        raise ValueError('broken exchange')
    def sector(e):
        pairs=[(pos[s],pos[sw(s)]) for s in first if e==1 or s!=sw(s)]
        # e_s + sign*e_swap(s), including twice each fixed point for sign=1.
        return positive([[a[i][j]+a[l][m]+e*(a[l][j]+a[i][m]) for j,m in pairs]
                         for i,l in pairs])
    return {'coupling':g,'retained':n,'reachable_tail':len(q),'energy':str(E),
            'trial_quotient':str(rq),'excess_over_claim':str(E-rq-delta),
            'even':sector(1),'odd':sector(-1)}

def main():
    rows=[]
    for a,b,delta,vec in TRIALS:
        rows.append({'interval':[a,b],'strict_gap_floor':delta,
                     'vertices':[check(g,70,vec,delta) for g in sorted({a,b})]})
    if [r['interval'] for r in rows]!=[[0,4],[4,10],[10,20],[10,10]]:raise ValueError()
    if [r['strict_gap_floor'] for r in rows]!=[11,11,11,12]:raise ValueError()
    dst=Path(__file__).resolve().parent/'evidence/two_loops.json'
    dst.parent.mkdir(exist_ok=True)
    dst.write_text(json.dumps(rows,indent=2)+'\n')
    print('PASS: full tail by analytic comparison; 7 exact vertex tests, gap >11 on [0,20], >12 at 10.')
if __name__=='__main__':main()
