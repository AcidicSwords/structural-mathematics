"""Exact source-derived prime-local finite-rank return compilation.

Finite-dimensional rational matrices; scalar lattice O = Z_(p) (rationals with
p-adically integral denominators). All nominal operators must be O-integral.

No full d*d nominal operator orbit is acquired in the production path.
A fresh, deliberately expensive ambient oracle is used only in small tests.

Basis update is exact: if v=sum_i lambda_i*b_i, select lambda_j of lowest
p-valuation. A negative valuation lets v replace b_j while retaining the
O-lattice. Strictly positive/zero valuation changes are distinguished from
plain rational span membership.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable
from sympy import Matrix, Rational


def vp(x, p: int) -> int | float:
    assert p >= 2
    z = Rational(x)
    if not z:
        return float('inf')
    numer, denom = abs(int(z.p)), int(z.q)
    a = 0
    while numer % p == 0:
        numer //= p
        a += 1
    while denom % p == 0:
        denom //= p
        a -= 1
    return a


def prime(p: int) -> bool:
    if p <= 1:
        return False
    for n in range(2, int(p**0.5)+1):
        if p % n == 0:
            return False
    return True


def mat(rows):
    return Matrix(rows)


def vectorize(M: Matrix) -> Matrix:
    return Matrix([M[i,j] for i in range(M.rows) for j in range(M.cols)])


@dataclass(frozen=True)
class Tagged:
    word: tuple[int, ...]
    matrix: Matrix
    provenance: tuple = ()  # (kind, error_label, actual_nominal_word)


class LocalBasis:
    """A minimal basis of an actual-word O-lattice, with source tags.

    No floating-point ranks or arbitrary rational spanning claims. Each new
    vector is either redundant, adds a rational direction, or replaces an
    earlier basis vector to improve its p-adic saturation.
    """
    def __init__(self, p, rows, cols):
        if not prime(p):
            raise ValueError('p must be prime')
        self.p, self.rows, self.cols = p, rows, cols
        self.basis: list[Tagged] = []
        self.replacements = 0
        self.extensions = 0

    def coordinates(self, M: Matrix):
        if M.shape != (self.rows, self.cols):
            raise ValueError('matrix shape mismatch')
        v = vectorize(M)
        if not self.basis:
            return [] if all(z == 0 for z in v) else None
        A = Matrix.hstack(*(vectorize(x.matrix) for x in self.basis))
        try:
            x, parameters = A.gauss_jordan_solve(v)
            assert not parameters.rows  # basis is rationally independent
            return list(x)
        except ValueError:
            return None

    def contains(self, M: Matrix) -> bool:
        c = self.coordinates(M)
        return c is not None and all(vp(x,self.p)>=0 for x in c)

    def insert(self, item: Tagged) -> str:
        c = self.coordinates(item.matrix)
        if c is None:
            self.basis.append(item)
            self.extensions += 1
            return 'rank'
        if not c:
            return 'redundant'
        j = min(range(len(c)), key=lambda i:vp(c[i],self.p))
        if vp(c[j],self.p) >= 0:
            return 'redundant'
        self.basis[j] = item
        self.replacements += 1
        return 'valuation'

    def equivalent(self, other: 'LocalBasis') -> bool:
        return self.rows == other.rows and self.cols == other.cols and self.p == other.p and all(other.contains(t.matrix) for t in self.basis) and all(self.contains(t.matrix) for t in other.basis)

    def verify_independent(self):
        if not self.basis:
            return True
        return Matrix.hstack(*(vectorize(x.matrix) for x in self.basis)).rank() == len(self.basis)

    def closure_certificate(self, actions, side='left'):
        if side not in ('left','right'):
            raise ValueError('invalid action side')
        for t in self.basis:
            for a in actions:
                x = a*t.matrix if side=='left' else t.matrix*a
                if not self.contains(x):
                    return False,t.word,x
        return True,None,None


def _validate_actions(actions, d,p):
    if not actions:
        raise ValueError('nonempty nominal alphabet required')
    for A in actions:
        if A.shape!=(d,d):
            raise ValueError('nominal matrix size mismatch')
        if any(vp(z,p)<0 for z in A):
            raise ValueError('nominal operator is not p-integral: boundedness absent')


def acquire(seed: Matrix, actions, p: int, side='left', max_layers=None):
    if side not in ('left','right'):
        raise ValueError('side')
    if not prime(p):
        raise ValueError('p must be prime')
    d = seed.rows if side=='left' else seed.cols
    actions = tuple(actions)
    _validate_actions(actions,d,p)
    basis=LocalBasis(p,seed.rows,seed.cols)
    basis.insert(Tagged((),seed))
    deepest=0
    changes=[]
    while True:
        old=tuple(basis.basis)
        changed=False
        for t in old:
            for a,A in enumerate(actions):
                M=A*t.matrix if side=='left' else t.matrix*A
                w=(a,)+t.word if side=='left' else t.word+(a,)
                status=basis.insert(Tagged(w,M))
                if status!='redundant':
                    changed=True
                    deepest=max(deepest,len(w))
                    changes.append((w,status))
        certificate=basis.closure_certificate(actions,side)
        if certificate[0]:
            break
        if not changed:
            # theoretical closure cannot fail if every current basis was expanded;
            # this guard detects a bug rather than silently asserting equality.
            raise AssertionError('orbit closure stalled without a certificate')
        if max_layers is not None and deepest>max_layers:
            raise RuntimeError('exceeded word budget; no closure claimed')
    assert basis.verify_independent()
    return {'basis':basis,'depth':deepest,'changes':changes,'closure':certificate[0]}


def project_left(C, basis:LocalBasis):
    if C.cols !=basis.rows:
        raise ValueError('projection shape')
    out=LocalBasis(basis.p,C.rows,basis.cols)
    for t in basis.basis:
        out.insert(Tagged(t.word,C*t.matrix))
    assert out.verify_independent()
    return out


def project_right(basis:LocalBasis, B):
    if basis.cols !=B.rows:
        raise ValueError('projection shape')
    out=LocalBasis(basis.p,basis.rows,B.cols)
    for t in basis.basis:
        out.insert(Tagged(t.word,t.matrix*B))
    assert out.verify_independent()
    return out


def product_lattices(X:LocalBasis,Y:LocalBasis):
    if X.p!=Y.p or X.cols!=Y.rows:
        raise ValueError('product types')
    out=LocalBasis(X.p,X.rows,Y.cols)
    for u in X.basis:
        for v in Y.basis:
            out.insert(Tagged(u.word+(-1,)+v.word,u.matrix*v.matrix,u.provenance+v.provenance))
    return out


def add_lattices(X:LocalBasis,Y:LocalBasis):
    if X.p!=Y.p or X.rows!=Y.rows or X.cols!=Y.cols:
        raise ValueError('sum types')
    out=LocalBasis(X.p,X.rows,X.cols)
    for u in X.basis+Y.basis:
        out.insert(u)
    return out


def labelled(basis,kind,j):
    out=LocalBasis(basis.p,basis.rows,basis.cols)
    for t in basis.basis:
        out.insert(Tagged(t.word,t.matrix,((kind,j,t.word),)))
    return out


def compile_returns(A,B,C,p,strengths=None):
    """Source-first P and Q_j, not the full nominal d*d orbit.

    P=span_O {A_w B}, Q_j=span_O {C_j A_w},
    H_j=span_O {C_j A_w B}. Each retained basis vector has an actual word.
    """
    A=tuple(A);C=tuple(C)
    if strengths is None:
        strengths=tuple(0 for _ in C)
    strengths=tuple(strengths)
    if len(strengths)!=len(C) or any(type(z) is not int for z in strengths):
        raise ValueError('integer strength per label required')
    scaledC=tuple((Rational(p)**strengths[j])*c for j,c in enumerate(C))
    if B.cols<1 or not C or any(c.shape != (B.cols,B.rows) for c in C):
        raise ValueError('invalid common port types')
    P=acquire(B,A,p,side='left')
    Q=[]
    for j,c in enumerate(scaledC):
        q=acquire(c,A,p,side='right')
        q['basis']=labelled(q['basis'],'suffix',j)
        Q.append(q)
    H=[labelled(project_left(c,P['basis']),'return',j) for j,c in enumerate(scaledC)]
    return {'P':P,'Q':Q,'H':H,'p':p,'A':A,'B':B,'C':C,
            'scaledC':scaledC,'strengths':strengths}



def retarget_returns(old,C,strengths=None):
    """Reuse only the nominal port lattice P when changing error labels.

    Remakes each Q_j and H_j exactly. Old C labels and their derived returns
    must never be silently treated as still valid. This does not claim B is a
    minimal common image for the new labels.
    """
    p=old['p']; A=old['A']; B=old['B'];C=tuple(C)
    strengths=tuple(0 for _ in C) if strengths is None else tuple(strengths)
    if len(strengths)!=len(C) or any(type(z) is not int for z in strengths) or \
       any(c.shape != (B.cols,B.rows) for c in C):
        raise ValueError('retarget invalid')
    scaledC=tuple((Rational(p)**strengths[j])*c for j,c in enumerate(C))
    P=old['P']
    Q=[]
    for j,c in enumerate(scaledC):
        q=acquire(c,A,p,'right')
        q['basis']=labelled(q['basis'],'suffix',j)
        Q.append(q)
    H=[labelled(project_left(c,P['basis']),'return',j) for j,c in enumerate(scaledC)]
    return {'P':P,'Q':Q,'H':H,'p':p,'A':A,'B':B,'C':C,
            'scaledC':scaledC,'strengths':strengths}


def marked_layer(chart,k:int):
    """Full ambient exact O-span of k *marked* errors B C_j.

    Produces P (sum_j H_j)^(k-1) (sum_j Q_j), with no new d*d orbit.
    Correlation inside each complete B*C_j is preserved.
    """
    if k<1:
        raise ValueError('requires positive marked count')
    H=chart['H'][0]
    Q=chart['Q'][0]['basis']
    for h in chart['H'][1:]:H=add_lattices(H,h)
    for q in chart['Q'][1:]:Q=add_lattices(Q,q['basis'])
    if k==1:
        return product_lattices(chart['P']['basis'],Q)
    current=H
    for _ in range(k-2):
        current=product_lattices(current,H)
    return product_lattices(product_lattices(chart['P']['basis'],current),Q)



def replay_marked_tag(chart, tag:Tagged, k:int):
    """Independent exact replay of one reduced basis term as an actual word.

    A return factor C_j A_w B labels one mark; the final suffix C_j A_v
    labels the last mark. Segment separators are -1 (action IDs are >=0).
    A failure returns False, not a fabricated positive witness.
    """
    if k<1 or len(tag.provenance)!=k:
        return False
    parts=[]; current=[]
    for a in tag.word:
        if a==-1:
            parts.append(tuple(current));current=[]
        elif isinstance(a,int) and 0<=a<len(chart['A']):
            current.append(a)
        else:
            return False
    parts.append(tuple(current))
    if len(parts)!=k+1:
        return False
    ops=chart['A'];d=chart['B'].rows;B=chart['B'];C=chart['scaledC']
    result=Matrix.eye(d)
    for i in range(k):
        kind,j,w=tag.provenance[i]
        if kind!=('suffix' if i==k-1 else 'return') or w!=parts[i+1] or not (0<=j<len(C)):
            return False
        for a in parts[i]:result=result*ops[a]
        result=result*B*C[j]
    for a in parts[-1]:result=result*ops[a]
    return result==tag.matrix


def full_ambient_oracle(A,p):
    d=A[0].rows
    return acquire(Matrix.eye(d),A,p,side='left')


def ambient_layer_reference(A,B,C,p,k):
    """Deliberately expensive independent oracle via full matrix orbit."""
    N=full_ambient_oracle(A,p)['basis']
    P=project_right(N,B)
    Q=[project_left(c,N) for c in C]
    H=[project_left(c,P) for c in C]
    return marked_layer({'P':{'basis':P},'Q':[{'basis':q} for q in Q], 'H':H},k),len(N.basis)


def witness_missing(candidate:LocalBasis,actual:LocalBasis):
    """Return actual word & exact rational coefficient valuations witnessing failure.

    Membership fails either in the rational span or at a negative p-local coefficient;
    this is a provenance certificate, *not* a scalar observer separator.
    """
    for x in actual.basis:
        c=candidate.coordinates(x.matrix)
        if c is None:
            return {'word':x.word,'reason':'new rational direction','coefficients':None}
        vals=[vp(v,candidate.p) for v in c]
        if any(v<0 for v in vals):
            return {'word':x.word,'reason':'new p-adic distinction','coefficients':[str(v) for v in c],
                    'valuations':['+inf' if v==float('inf') else int(v) for v in vals]}
    return None


def prime_local_profile_cardinality(E:Matrix,p:int,precision:int):
    """Cardinality of im(E : O^cols -> (O/p^b)^rows), exact via Smith.

    The input entries are rational p-integral. The common denominator is a
    p-unit and does not change Smith valuation factors.
    """
    from math import lcm
    from sympy.matrices.normalforms import smith_normal_form
    from sympy.polys.domains import ZZ
    if precision<1 or not prime(p):
        raise ValueError('invalid precision/prime')
    denominators=[int(Rational(x).q) for x in E]
    if any(vp(x,p)<0 for x in E):
        raise ValueError('profile matrix not p-integral')
    den=lcm(*denominators) if denominators else 1
    if den%p==0:
        # p-integral fractions can have a cancellable p factor, but Sympy
        # rationals are reduced; this branch would signal a violated premise.
        raise AssertionError('p-unit denominator promised')
    integral=(den*E).applyfunc(lambda x:int(x))
    S=smith_normal_form(integral,domain=ZZ)
    valuations=sorted(vp(S[i,i],p) for i in range(min(S.shape)) if S[i,i])
    digit_lengths=[max(precision-int(v),0) for v in valuations]
    return {'rational_hankel_rank':E.rank(),
            'smith_valuations': [int(v) for v in valuations],
            'modulus':p**precision,
            'profile_cardinality':p**sum(digit_lengths),
            'profile_binary_bits': (sum(digit_lengths) if p==2 else None),
            'digit_lengths':digit_lengths}


def compile_scalar_return_observer(return_actions, left_row, right_col, p, precision):
    """Two-sided *scalar* Hankel realization of a finite returned alphabet.

    The source returns H_j are complete actual matrices; unlike the source
    port chart, this quotient preserves ONLY the scalar series l H_w b.
    The reachable/observable lattices are generated by actual return words.
    Smith factors price information to precision p**precision exactly.
    """
    H=tuple(return_actions)
    if not H or any(h.shape!=H[0].shape for h in H) or H[0].rows!=H[0].cols:
        raise ValueError('return alphabet not square')
    r=H[0].rows
    if left_row.shape !=(1,r) or right_col.shape !=(r,1):
        raise ValueError('scalar endpoint mismatch')
    _validate_actions(H,r,p)
    if any(vp(z,p)<0 for z in left_row) or any(vp(z,p)<0 for z in right_col):
        raise ValueError('scalar endpoints must be p-integral')
    D=acquire(left_row,H,p,'right')['basis']
    R=acquire(right_col,H,p,'left')['basis']
    E=Matrix(len(D.basis),len(R.basis),
            lambda i,j:(D.basis[i].matrix*R.basis[j].matrix)[0,0])
    result=prime_local_profile_cardinality(E,p,precision)
    result.update({'ambient_port_dimension':r,'left_orbit_rank':len(D.basis),
                   'right_orbit_rank':len(R.basis),
                   'hankel_matrix':[[str(E[i,j]) for j in range(E.cols)] for i in range(E.rows)],
                   'left_words':[t.word for t in D.basis],
                   'right_words':[t.word for t in R.basis],
                   'left_closure':D.closure_certificate(H,'right')[0],
                   'right_closure':R.closure_certificate(H,'left')[0]})
    return result
