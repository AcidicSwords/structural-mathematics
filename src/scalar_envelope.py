"""SC.06/07: exact all-prime scalar denominator envelope on a Hankel chart.

Rational explicit matrices; no factorization of denominators. Stable=False
is a mathematical failure of the bounded-denominator contract, not a cap.
"""
from collections import deque
from math import lcm
from sympy import Matrix, Rational, zeros
from sympy.matrices.normalforms import hermite_normal_form


def orbit_basis(seed, actions):
    if not any(seed): return []
    basis=[seed]; queue=deque([seed])
    while queue:
        v=queue.popleft()
        for T in actions:
            u=T*v
            if Matrix.hstack(*basis,u).rank()>len(basis):
                basis.append(u); queue.append(u)
    return basis


def lattice(cols,n):
    if not cols: return zeros(n,0)
    A=Matrix.hstack(*cols)
    denom=lcm(*(int(x.q) for x in A))
    return hermite_normal_form(Matrix(A.rows,A.cols,lambda i,j:int(A[i,j]*denom)))/denom


def coords(H,x):
    if not H.cols: return [] if not any(x) else None
    try: v,params=H.gauss_jordan_solve(x)
    except ValueError: return None
    assert not params.rows
    return list(v)


def minimal_chart(c,actions,b):
    """Coordinates xY; X,Y chosen from actual prefix/suffix orbit bases."""
    P=orbit_basis(c.T,[T.T for T in actions]); S=orbit_basis(b,actions)
    if not P or not S: return None
    X0=Matrix.hstack(*P).T;Y0=Matrix.hstack(*S)
    E=X0*Y0
    ii=list(E.T.rref()[1])
    if not ii: return None
    X=X0[ii,:]
    jj=list((X*Y0).rref()[1]);Y=Y0[:,jj]
    H=X*Y;I=H.inv()
    return c*Y,[I*X*T*Y for T in actions],I*X*b,X,Y


def scalar_envelope(c,actions,b):
    c=Matrix(c);b=Matrix(b);actions=[Matrix(T) for T in actions]
    if c.rows!=1 or b.cols!=1 or c.cols!=b.rows or any(T.shape!=(b.rows,b.rows) for T in actions):
        raise ValueError('source dimensions')
    if any(not x.is_Rational for M in [c,b]+actions for x in M):
        raise ValueError('rational source required')
    chart=minimal_chart(c,actions,b)
    if chart is None: return {'rank':0,'stable':True,'denominator':1,'chart':None}
    c0,Ts,b0,X,Y=chart;r=c0.cols
    H=lattice([c0.T],r)
    for _ in range(r-1):
        cols=[H[:,j] for j in range(H.cols)]
        H=lattice(cols+[T.T*v for T in Ts for v in cols],r)
    assert H.cols==r
    for a,T in enumerate(Ts):
        for j in range(r):
            q=coords(H,T.T*H[:,j]); assert q is not None
            if any(z.q!=1 for z in q):
                return {'rank':r,'stable':False,'denominator':None,'chart':chart,
                        'failure':(a,j,q),'basis':H}
    denom=lcm(*(int(x.q) for x in (H.T*b0)))
    return {'rank':r,'stable':True,'denominator':denom,'chart':chart,'basis':H}
