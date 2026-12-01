"""Numerical LP proposes certificates; geometry.check accepts only exact ones.
This is not an implementation of worst-case polynomial-time exact LP.
"""
from fractions import Fraction as F
from geometry import check, need


def _sparse(rows,n):
    from scipy.sparse import coo_matrix
    rr=[];cc=[];vv=[]
    for i,row in enumerate(rows):
        for j,v in row.items():
            if v:rr.append(i);cc.append(j);vv.append(float(v))
    return coo_matrix((vv,(rr,cc)),shape=(len(rows),n)).tocsc()


def add(row,i,v):row[i]=row.get(i,0)+v


def flow_lp(Q,alpha):
    import numpy as np
    from scipy.optimize import linprog
    n=len(Q.gates);d=Q.d;slots={};k=n
    for i,(op,a,b) in enumerate(Q.gates):
        if op!='leaf':slots[i]=(k,k+1);k+=2
    slack=k;size=k+d;rows=[{i:1} for i in range(n)];rhs=[int(i==Q.root) for i in range(n)]
    for i,(op,a,b) in enumerate(Q.gates):
        if op=='leaf':continue
        u,v=slots[i];add(rows[a],u,-1);add(rows[b],v,-1)
        if op=='+':rows.append({i:-1,u:1,v:1});rhs.append(0)
        else:rows.extend(({i:-1,u:1},{i:-1,v:1}));rhs.extend((0,0))
    projected=[{slack+j:1} for j in range(d)]
    for i,(op,a,b) in enumerate(Q.gates):
        if op=='leaf':
            for j,v in enumerate(b):
                if v:projected[j][i]=v
    rows.extend(projected);rhs.extend(alpha)
    c=np.zeros(size);c[slack:]=-1
    r=linprog(c,A_eq=_sparse(rows,size),b_eq=np.array(rhs,dtype=float),bounds=(0,None),method='highs')
    return r,slots


def separating_lp(Q,alpha):
    import numpy as np
    from scipy.optimize import linprog
    d=Q.d;n=len(Q.gates);rows=[];rhs=[]
    for i,(op,a,b) in enumerate(Q.gates):
        if op=='leaf':
            row={d+i:1}
            for j,k in enumerate(b):
                if k:row[j]=-k
            rows.append(row);rhs.append(0)
        elif op=='+':rows.extend(({d+i:1,d+a:-1},{d+i:1,d+b:-1}));rhs.extend((0,0))
        else:
            row={d+i:1};add(row,d+a,-1);add(row,d+b,-1);rows.append(row);rhs.append(0)
    row={d+Q.root:-1}
    for j,k in enumerate(alpha):
        if k:row[j]=k
    rows.append(row);rhs.append(-1)
    return linprog(np.r_[np.ones(d),np.zeros(n)],A_ub=_sparse(rows,d+n),b_ub=np.array(rhs,dtype=float),bounds=[(1,None)]*d+[(None,None)]*n,method='highs')


def discover(Q,alpha):
    """Returns checked certificate or None (unresolved). No false solver authority."""
    need(len(alpha)==Q.d and all(type(v) is int and v>=0 for v in alpha),'numerator exponent')
    try:
        r,slots=flow_lp(Q,alpha)
        if r.success:
            for cap in (100,10000,1000000,1000000000):
                rat=lambda x:F(float(x)).limit_denominator(cap)
                cert={'kind':'optimal','masses':tuple(rat(x) for x in r.x[:len(Q.gates)]),
                      'edges':tuple(tuple(rat(r.x[k]) for k in slots[i]) if i in slots else () for i in range(len(Q.gates))),
                      'w':tuple(rat(-x) for x in r.eqlin.marginals[-Q.d:])}
                try:check(Q,alpha,cert);return cert
                except ValueError:pass
        elif r.status==2:
            s=separating_lp(Q,alpha)
            if s.success:
                for cap in (100,10000,1000000,1000000000):
                    cert={'kind':'outside','w':tuple(F(float(x)).limit_denominator(cap) for x in s.x[:Q.d])}
                    try:check(Q,alpha,cert);return cert
                    except ValueError:pass
    except (ValueError,OverflowError,RuntimeError):pass
    return None
