"""Exact shared-structure differences using positive residuals, no subtraction.
Zero residual is None, not a positive circuit leaf.
"""
from geometry import Builder, need
from fractions import Fraction as F


def lift(C, increments):
    """Increase actual leaf occurrences by specified positive monomials.
    Each key is an original leaf ID; all occurrences of that shared leaf change.
    Returns (builder, original root, changed root, residual root or None).
    The constructed circuit gives changed = original + residual identically.
    """
    B=Builder(C.d);old=[];new=[];res=[]
    need(all(type(i) is int and 0<=i<len(C.gates) and C.gates[i][0]=='leaf' for i in increments),'only leaf edits')
    def plus(a,b):return b if a is None else a if b is None else B.add(a,b)
    def times(a,b):return None if a is None or b is None else B.mul(a,b)
    for i,(op,a,b) in enumerate(C.gates):
        if op=='leaf':
            u=B.leaf(b,a);v=None
            if i in increments:
                k,e=increments[i];v=B.leaf(e,k)
            old.append(u);res.append(v);new.append(plus(u,v))
        else:
            old.append(B.op(op,old[a],old[b]))
            new.append(B.op(op,new[a],new[b]))
            res.append(plus(res[a],res[b]) if op=='+' else plus(times(res[a],old[b]),times(new[a],res[b])))
    # validate all constructed nodes, including possibly unused residuals
    B.finish(new[C.root])
    return B,old[C.root],new[C.root],res[C.root]


def signed_pair(gates,d):
    """Represent a signed integer polynomial circuit as positive DAG difference.
    Leaves: ('leaf', rational, exponent); binary '+','-','*'.
    Return (builder, positive root or None, negative root or None).
    """
    B=Builder(d);pairs=[]
    def add(a,b):return b if a is None else a if b is None else B.add(a,b)
    def mul(a,b):return None if a is None or b is None else B.mul(a,b)
    for i,(op,a,b) in enumerate(gates):
        if op=='leaf':
            a=F(a);need(len(b)==d and all(type(k) is int and k>=0 for k in b),'exponent')
            pairs.append((B.leaf(b,a) if a>0 else None,B.leaf(b,-a) if a<0 else None));continue
        need(op in ('+','-','*') and type(a) is int and type(b) is int and 0<=a<i and 0<=b<i,'signed gate')
        p,n=pairs[a];q,m=pairs[b]
        if op=='-':q,m=m,q
        if op=='*':pairs.append((add(mul(p,q),mul(n,m)),add(mul(p,m),mul(n,q))))
        else:pairs.append((add(p,q),add(n,m)))
    need(pairs,'nonempty signed circuit');return B,*pairs[-1]


def kronecker_bound(gates,d):
    """Return syntactic total degree D, base B>D and injective substitution powers.
    No expanded polynomial; exponents have polynomial bit length in input size.
    """
    degrees=[]
    for i,(op,a,b) in enumerate(gates):
        if op=='leaf':
            need(len(b)==d and all(type(k) is int and k>=0 for k in b),'exponent');degrees.append(sum(b))
        else:
            need(op in ('+','-','*') and type(a) is int and type(b) is int and 0<=a<i and 0<=b<i,'signed gate')
            degrees.append(degrees[a]+degrees[b] if op=='*' else max(degrees[a],degrees[b]))
    need(degrees,'nonempty circuit');D=degrees[-1];B=max(2,D+1);return D,B,tuple(B**i for i in range(d))


def rational_pair(gates,d):
    """Positive rational DAG (+,*,/) -> shared positive numerator/denominator.
    Strictly positive leaves; no division by zero on x>0.
    """
    B=Builder(d);one=B.constant();pairs=[]
    for i,(op,a,b) in enumerate(gates):
        if op=='leaf':pairs.append((B.leaf(b,a),one));continue
        need(op in ('+','*','/') and type(a) is int and type(b) is int and 0<=a<i and 0<=b<i,'positive rational gate')
        p,q=pairs[a];r,s=pairs[b]
        if op=='+':pairs.append((B.add(B.mul(p,s),B.mul(r,q)),B.mul(q,s)))
        elif op=='*':pairs.append((B.mul(p,r),B.mul(q,s)))
        else:pairs.append((B.mul(p,s),B.mul(q,r)))
    need(pairs,'nonempty rational circuit');p,q=pairs[-1];return B.finish(p),B.finish(q)


def amplitude_witness(poly,d):
    """Nonzero explicit sparse real-rational polynomial -> positive integer
    amplitude with nonzero value. Each coordinate is in 1..initial support size.
    Descartes' rule guarantees a choice at each step. Exact evaluation can be big.
    """
    from fractions import Fraction as F
    P={tuple(e):F(c) for e,c in poly.items() if c};need(P and all(len(e)==d for e in P),'nonzero sparse polynomial');k=len(P);amp=[]
    for _ in range(d):
        for a in range(1,k+1):
            S={}
            for e,c in P.items():S[e[1:]]=S.get(e[1:],F(0))+c*a**e[0]
            S={e:c for e,c in S.items() if c}
            if S:P=S;amp.append(a);break
        else:raise AssertionError('Descartes choice failed')
    return tuple(amp),P[()]


def signed_uniform_vanish(R,Q):
    """R is already an explicit exact signed polynomial, not an implicit DAG.
    Return a certificate for |R|/Q -> 0, or a concrete amplitude and direction
    refuting it, or unresolved. Does not assert R is another expression's difference.
    """
    from discover import discover
    from geometry import check,dot
    R={tuple(e):F(c) for e,c in R.items() if c};need(all(len(e)==Q.d and all(type(k) is int and k>=0 for k in e) for e in R),'signed support')
    if not R:return {'status':'ZERO_POLYNOMIAL','delta':None,'certificates':[]}
    proofs=[];unresolved=False
    for a in R:
        cert=discover(Q,a)
        if cert is None:unresolved=True;continue
        z=check(Q,a,cert)
        if z['status']!='VANISHES':
            w=tuple(map(F,cert['w']));m=min(dot(e,w) for e in R);q=Q.order(w);need(m<=q,'not a breaker')
            face={e:c for e,c in R.items() if dot(e,w)==m};amp,c=amplitude_witness(face,Q.d)
            return {'status':'NONVANISHING_WITNESS','w':w,'amplitude':amp,'order':m-q,'leading':c/Q.leading(w,amp)[1]}
        proofs.append((a,cert,z['delta']))
    if unresolved:return {'status':'UNRESOLVED'}
    return {'status':'VANISHES','delta':min(z[2] for z in proofs),'certificates':proofs}
