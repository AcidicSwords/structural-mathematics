"""Constructive exact observation grammar over Z/mZ.

Given *actual* finite linear operators and an initial scalar receiver, compute
its least all-future additive behavioral quotient by certified dual closure.

The ring is a finite principal ideal ring Z/mZ (m>=2). All arithmetic in
Hermite certificates is over ZZ. No field-rank surrogates are used.

The optional source adapter discovers binary signed-Weyl support from a
succinct k-bit matrix expression and compiles an exact m-valued phase marginal
without constructing the 2^k-dimensional physical state.
"""
from __future__ import annotations
from dataclasses import dataclass
from math import prod, gcd
from collections import deque
from typing import Sequence
from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form


def _ints(M: Matrix) -> Matrix:
    if any(x.q != 1 for x in M):
        raise ArithmeticError('proposed integer certificate has a fractional entry')
    return M.applyfunc(int)


def _row_basis(m: int, n: int, rows: Sequence[tuple[int, ...]]) -> Matrix:
    if n == 0:
        raise ValueError('zero dimensional carrier is unsupported')
    if any(len(v) != n for v in rows):
        raise ValueError('wrong row dimension')
    parent = Matrix([list(map(lambda z: int(z) % m, v)) for v in rows] +
                    [[m * (i==j) for j in range(n)] for i in range(n)])
    B = hermite_normal_form(parent.T).T
    if B.shape != (n, n):
        raise ArithmeticError('HNF failed to return full lattice rank')
    return _ints(B)


def _row_membership(row: Sequence[int], basis: Matrix, inverse: Matrix | None = None) -> bool:
    x = Matrix([list(row)]) * (inverse if inverse is not None else basis.inv())
    return all(z.q == 1 for z in x)


def _canon_cols(H: Matrix, v: Sequence[int]) -> tuple[int, ...]:
    """Canonical representative of Z^n/H Z^n for a column Hermite basis."""
    n = H.rows
    if H.shape != (n, n) or len(v) != n:
        raise ValueError('bad HNF quotient shape')
    w = [int(x) for x in v]
    for j in range(n-1, -1, -1):
        d = int(H[j,j])
        assert d > 0
        q, _ = divmod(w[j], d)
        if q:
            for i in range(j+1):
                w[i] -= q*int(H[i,j])
        assert 0 <= w[j] < d
    return tuple(w)


@dataclass
class ClosureCertificate:
    modulus: int
    operators: tuple[Matrix, ...]
    receiver: tuple[int, ...]
    witness_rows: tuple[tuple[int, ...], ...]
    witness_words: tuple[tuple[int, ...], ...]
    lattice_basis: Matrix
    kernel_basis: Matrix
    quotient_hnf: Matrix
    state_count: int
    candidate_checks: int

    @property
    def n(self) -> int: return len(self.receiver)

    @property
    def generators(self) -> int: return len(self.witness_rows)

    def output(self, v: Sequence[int]) -> int:
        return sum(a*b for a,b in zip(self.receiver,v)) % self.modulus

    def encode(self, v: Sequence[int]) -> tuple[int, ...]:
        return _canon_cols(self.quotient_hnf, v)

    def step(self, code: Sequence[int], action: int) -> tuple[int, ...]:
        if not 0 <= action < len(self.operators):
            raise IndexError(action)
        next_col = self.operators[action] * Matrix(list(code))
        return self.encode([int(x) for x in next_col])

    def evaluate(self, v: Sequence[int], word: Sequence[int]) -> int:
        c = self.encode(v)
        for a in word:
            c = self.step(c,a)
        return self.output(c)

    def check(self) -> None:
        m,n=self.modulus,self.n
        if m<2 or len(self.witness_rows)!=len(self.witness_words):
            raise AssertionError('invalid signature')
        if any(T.shape!=(n,n) for T in self.operators):
            raise AssertionError('invalid matrices')
        # Provenance of every generating row, with chronological physical words.
        f = Matrix([list(self.receiver)])
        for row, physical_word in zip(self.witness_rows,self.witness_words):
            w = f
            for a in reversed(physical_word):
                w = w*self.operators[a]
            if tuple(int(z)%m for z in w)!=tuple(z%m for z in row):
                raise AssertionError('false row provenance')
        if self.lattice_basis != _row_basis(m,n,self.witness_rows):
            raise AssertionError('invalid generated lattice')
        inv=self.lattice_basis.inv()
        if not _row_membership(self.receiver,self.lattice_basis,inv):
            raise AssertionError('missing receiver')
        for i in range(n):
            for T in self.operators:
                if not _row_membership(list(self.lattice_basis.row(i)*T),self.lattice_basis,inv):
                    raise AssertionError('not closed under an actual action')
        K = _ints(m*inv)
        if K != self.kernel_basis or hermite_normal_form(K)!=self.quotient_hnf:
            raise AssertionError('inconsistent kernel/quotient charts')
        if any(z %m !=0 for z in self.lattice_basis*self.kernel_basis):
            raise AssertionError('not a kernel')
        for A in self.operators:
            if any(z.q != 1 for z in self.kernel_basis.inv()*A*self.kernel_basis):
                raise AssertionError('kernel not operator-invariant')
        if self.state_count != abs(int(self.quotient_hnf.det())):
            raise AssertionError('incorrect exact state cardinality')
        if self.state_count != m**n//abs(int(self.lattice_basis.det())):
            raise AssertionError('incorrect dual index')

    def breaker(self, proposed_rows: Sequence[Sequence[int]]):
        """Either certify arbitrary proposed linear observer sufficient,
        or construct an actual future word and physical state difference.

        The returned v satisfies all proposed rows L(v)=0 mod m but a legal
        continuation w yields a nonzero protected scalar.
        """
        m,n=self.modulus,self.n
        candidate=_row_basis(m,n,[tuple(int(z)%m for z in r) for r in proposed_rows])
        cinv=candidate.inv()
        K=_ints(m*cinv)
        for row,word in zip(self.witness_rows,self.witness_words):
            if _row_membership(row,candidate,cinv):
                continue
            for i in range(n):
                v=tuple(int(K[j,i])%m for j in range(n))
                value=sum(a*b for a,b in zip(row,v))%m
                if value:
                    if any(sum(a*b for a,b in zip(L,v))%m for L in proposed_rows):
                        raise AssertionError('invalid counterexample')
                    return {'sufficient':False, 'distinguishing_word':word,
                            'difference_state':v,'observed_nonzero':value,
                            'candidate_code':tuple(sum(a*b for a,b in zip(L,v))%m for L in proposed_rows)}
            raise ArithmeticError('dual separation failure')
        return {'sufficient':True, 'distinguishing_word':None}


def compile_closure(m: int, operators: Sequence[Sequence[Sequence[int]]],
                    receiver: Sequence[int], max_dimension: int = 96) -> ClosureCertificate:
    """Finite Hermite exploration; each added row is an actual word observation.

    Termination bound: at most floor(log_2(m**n)) strict module increases,
    since every new row enlarges a finite R-submodule by index >=2.
    """
    if m<2: raise ValueError('modulus must be >=2')
    n=len(receiver)
    if n<=0 or n>max_dimension:
        raise ValueError('dimension unsupported for this exact HNF implementation')
    ops=tuple(Matrix(A).applyfunc(lambda a:int(a)%m) for A in operators)
    if any(T.shape!=(n,n) for T in ops):
        raise ValueError('operator shape mismatch')
    init=tuple(int(z)%m for z in receiver)
    rows=[init]; words=[()]
    B=_row_basis(m,n,rows)
    inv=B.inv()
    q=deque([0]); checks=0
    while q:
        source=q.popleft()
        w=Matrix([list(rows[source])])
        for i,T in enumerate(ops):
            checks+=1
            successor=tuple(int(z)%m for z in (w*T))
            if _row_membership(successor,B,inv):
                continue
            rows.append(successor)
            # Row c*T_i corresponds physically to i executed before the
            # previous physical actions, so the chronological word is prepended.
            words.append((i,)+words[source])
            B=_row_basis(m,n,rows)
            inv=B.inv()
            q.append(len(rows)-1)
            if len(rows)>n*m.bit_length():
                raise ArithmeticError('unexpectedly long modular closure')
    K=_ints(m*inv)
    KH=hermite_normal_form(K)
    N=abs(int(KH.det()))
    cert=ClosureCertificate(m,ops,init,tuple(rows),tuple(words),B,K,KH,N,checks)
    cert.check()
    return cert


def _bit_basis(vectors: Sequence[int]) -> tuple[int, ...]:
    basis={}
    for x in vectors:
        while x:
            hi=x.bit_length()-1
            if hi in basis: x^=basis[hi]
            else: basis[hi]=x; break
    return tuple(basis[k] for k in sorted(basis,reverse=True))


def source_wave_grammar(k: int, m: int, q: int,
                        operations: Sequence[Sequence[tuple[int,int,int]]]):
    """Find a phase basis from actual integer source terms (weight,mask,shift).

    This certificate tests exact observability of the WHOLE LETTER, not an
    invented grammar in which each summed monomial can be applied separately.
    """
    from wave_coset import CosetObserver, sign, modes
    if k<0 or q<0 or q >=(1<<k): raise ValueError('invalid source')
    # Consolidate monomials, then eliminate phases whose sign is invisible:
    # c*Z_a = c*I whenever 2*c=0 modulo m, regardless of a.
    canon=[]
    for terms in operations:
        coeff={}
        for w,a,h in terms:
            if a<0 or h<0 or a>=(1<<k) or h>=(1<<k):
                raise ValueError('operator mask out of range')
            coeff[a,h]=(coeff.get((a,h),0)+w)%m
        simplified={}
        for (a,h),w in coeff.items():
            if not w: continue
            key=(0 if (2*w)%m==0 else a,h)
            simplified[key]=(simplified.get(key,0)+w)%m
        canon.append(tuple((w,a,h) for (a,h),w in sorted(simplified.items()) if w))
    masks=[a for op in canon for _,a,_ in op if a]
    basis=_bit_basis(masks)
    obs=CosetObserver(k,m,q,basis)
    n=1<<len(basis)
    if n>96: raise ValueError('discovered phase rank too high for explicit marginal HNF')
    modes_by_mask={a:i for i,a in enumerate(modes(basis))}
    matrices=[]
    for op in canon:
        A=[[0]*n for _ in range(n)]
        for w,a,h in op:
            ph=modes_by_mask[a]; sh=obs.project(h);factor=sign(q&h)
            for y in range(n):
                A[y][y^sh]=(A[y][y^sh]+w*factor*sign(ph&y))%m
        matrices.append(A)
    return obs,tuple(canon),tuple(matrices)


def compile_source_wave(k: int, m: int, q: int,
                        operations: Sequence[Sequence[tuple[int,int,int]]]):
    obs,canon,ops=source_wave_grammar(k,m,q,operations)
    cert=compile_closure(m,ops,[1]*(1<<obs.r))
    return obs,canon,cert



def invariant_factors(cert: ClosureCertificate) -> tuple[int, ...]:
    """Cyclic orders of the exact additive behavioral quotient."""
    from sympy.matrices.normalforms import smith_normal_form
    from sympy.polys.domains import ZZ
    D=smith_normal_form(cert.quotient_hnf, domain=ZZ)
    factors=tuple(abs(int(D[i,i])) for i in range(cert.n))
    assert prod(factors)==cert.state_count and all(cert.modulus%d==0 for d in factors)
    return factors


def zero_orbit_count(cert: ClosureCertificate) -> int:
    """Sharp number of zero-test profiles IF linear combinations of
    any finite set of lawful future numerical observations are allowed.

    Under this stronger receiver, state vectors in the minimal additive
    quotient are identified iff they are related by one unit of Z/mZ.
    """
    f=invariant_factors(cert)
    m=cert.modulus
    unit_group=[u for u in range(m) if gcd(u,m)==1]
    s=sum(prod(gcd(x,u-1) for x in f) for u in unit_group)
    assert s%len(unit_group)==0
    return s//len(unit_group)


def pullback_word(cert: ClosureCertificate, physical_word: Sequence[int]) -> tuple[int, ...]:
    """Obtain final scalar as one initial-state linear test, without
    propagating any initial state. Physical actions execute left to right."""
    r=Matrix([list(cert.receiver)])
    for a in reversed(physical_word):
        r=r*cert.operators[a]
    return tuple(int(x)%cert.modulus for x in r)


def sparse_physical_step(state: dict[int,int], source_terms: Sequence[tuple[int,int,int]],
                         modulus: int) -> dict[int,int]:
    """Independent physical-state oracle, without a 2^k dense array."""
    result={}
    for y,amplitude in state.items():
        for weight,phase_mask,shift_mask in source_terms:
            x=y^shift_mask
            signed=-1 if ((x&phase_mask).bit_count()%2) else 1
            result[x]=(result.get(x,0)+amplitude*weight*signed)%modulus
    return {x:a for x,a in result.items() if a}


def sparse_physical_observation(state: dict[int,int], receiver_mask: int, modulus: int) -> int:
    return sum((-1 if ((x&receiver_mask).bit_count()%2) else 1)*v for x,v in state.items())%modulus



def physical_representative(obs, y: int) -> int:
    """Solve the binary phase projection pi(x)=y by XOR elimination."""
    if y<0 or y >=(1<<obs.r):
        raise ValueError('invalid projected address')
    columns={}
    for bit in range(obs.k):
        z=obs.project(1<<bit)
        x=1<<bit
        while z:
            pivot=z.bit_length()-1
            if pivot in columns:
                z ^= columns[pivot][0]
                x ^= columns[pivot][1]
            else:
                columns[pivot]=(z,x)
                break
    z=y; x=0
    while z:
        pivot=z.bit_length()-1
        if pivot not in columns:
            raise ValueError('the phase map is not surjective')
        z ^= columns[pivot][0]
        x ^= columns[pivot][1]
    assert obs.project(x)==y
    return x

def source_pair_cancellation(obs, cert: ClosureCertificate, physical_word: Sequence[int]) -> dict:
    """Count ordered pairs of positive point impulses whose terminal
    scalar waves interfere to exactly zero modulo m. No 2^k enumeration."""
    from wave_coset import sign, independent
    initial=pullback_word(cert,physical_word)
    if independent(list(obs.phase_basis)+[obs.q]):
        # The q sign varies freely on each phase fiber when q is independent.
        fiber=1<<(obs.k-obs.r-1)
        amplitudes={a:0 for a in range(obs.m)}
        for val in initial:
            amplitudes[val%obs.m]+=fiber
            amplitudes[-val%obs.m]+=fiber
    else:
        fiber=1<<(obs.k-obs.r)
        amplitudes={a:0 for a in range(obs.m)}
        for y,val in enumerate(initial):
            x=physical_representative(obs,y)
            amplitudes[(val*sign(obs.q&x))%obs.m]+=fiber
    assert sum(amplitudes.values())==(1<<obs.k)
    count=sum(amplitudes[a]*amplitudes[-a%obs.m] for a in range(obs.m))
    return {'wave_row':initial,'amplitudes':amplitudes,
            'zero_ordered_pairs':count,'total_ordered_pairs':1<<(2*obs.k)}