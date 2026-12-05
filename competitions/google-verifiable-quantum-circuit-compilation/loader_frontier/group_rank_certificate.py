"""Exact rational lower bounds for fixed-dictionary, group-rank PSD fits.

The input target and dictionaries are exact rational matrices. A certificate
must specify exclusive receiver rows, their block sizes and PSD thresholds.
No numerical eigensolver or coordinate-descent result is trusted.
"""
from fractions import Fraction as Q


def matrix(rows):
    out = [[Q(x) for x in row] for row in rows]
    if not out or not out[0] or any(len(row) != len(out[0]) for row in out):
        raise ValueError('empty or ragged matrix')
    return out


def transpose(a):
    return list(map(list, zip(*a)))


def mul(a, b):
    if len(a[0]) != len(b):
        raise ValueError('matrix dimension mismatch')
    bt = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in bt] for row in a]


def psd(a):
    """Exact Schur complement test, including singular zero pivots."""
    if a != transpose(a):
        return False
    a = [row[:] for row in a]
    while a:
        p = a[0][0]
        if p < 0 or (p == 0 and any(a[0][1:])):
            return False
        if p:
            a = [[a[i][j] - a[i][0]*a[0][j]/p
                  for j in range(1, len(a))] for i in range(1, len(a))]
        else:
            a = [row[1:] for row in a[1:]]
    return True


def certify(target, dictionaries, caps, receivers, thresholds, beta):
    """Return a certified squared Frobenius-error lower bound.

    K = sum(P_r.T G_r P_r), G_r PSD, rank(G_r) <= caps[r].
    L_r P_s.T = 0 for s != r. Require beta I >= L L.T and
    (L T L.T)_rr >= thresholds[r] I wherever d_r > caps[r].
    A zero threshold skips that block's diagonal contribution.
    """
    t = matrix(target)
    p = [matrix(x) for x in dictionaries]
    ls = [matrix(x) for x in receivers]
    ds = [Q(x) for x in thresholds]
    b = Q(beta)
    if t != transpose(t) or not len(p) == len(caps) == len(ls) == len(ds):
        raise ValueError('invalid target or group lengths')
    if not p or b <= 0 or any(type(c) is not int or c < 0 for c in caps) or any(x < 0 for x in ds):
        raise ValueError('invalid rank or spectral bound')
    n = len(t)
    if any(len(x[0]) != n for x in p + ls):
        raise ValueError('invalid receiver/dictionary width')
    for r, lr in enumerate(ls):
        for s, ps in enumerate(p):
            if s != r and any(x for row in mul(lr, transpose(ps)) for x in row):
                raise ValueError('receiver is not group-exclusive')
    l = [row for lr in ls for row in lr]
    gram = mul(l, transpose(l))
    if not psd([[(b if i == j else Q(0))-v for j, v in enumerate(row)]
                for i, row in enumerate(gram)]):
        raise ValueError('invalid receiver norm bound')
    h = mul(mul(l, t), transpose(l))
    groups = [r for r, lr in enumerate(ls) for _ in lr]
    lower = sum(v*v for i, row in enumerate(h) for j, v in enumerate(row)
                if groups[i] != groups[j])
    start = 0
    for lr, c, delta in zip(ls, caps, ds):
        d = len(lr)
        if delta and d > c:
            block = [[h[start+i][start+j] - (delta if i == j else 0)
                      for j in range(d)] for i in range(d)]
            if not psd(block):
                raise ValueError('invalid block spectral threshold')
            lower += (d-c)*delta*delta
        start += d
    return lower/(b*b)
