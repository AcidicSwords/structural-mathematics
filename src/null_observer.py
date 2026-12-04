"""Exact zero-response (annihilator) calculus for goal-relative signed matrix waves.

The protected receiver returns only whether a programmable linear combination
of Walsh coset outputs is ZERO modulo m.  The full code is from wave_coset.py;
its canonical unit orbit is the coarsest all-future zero-test representation
when all modular linear combinations of coset phase probes are admitted.

No probabilistic assumptions, floating point, or symbolic black box.
"""
from __future__ import annotations
from dataclasses import dataclass
from itertools import product
from math import gcd, prod
from typing import Iterable

from wave_coset import CosetObserver


def units(m: int) -> tuple[int,...]:
    if m < 2:
        raise ValueError('modulus must be at least 2')
    return tuple(u for u in range(m) if gcd(u, m) == 1)


def zero_probe(profile: Iterable[int], coefficients: Iterable[int], m: int) -> bool:
    p, c = tuple(profile), tuple(coefficients)
    if len(p) != len(c):
        raise ValueError('probe has wrong arity')
    return sum(a * b for a, b in zip(p, c)) % m == 0


def scale_code(obs: CosetObserver, code: dict[int,int], u: int) -> dict[int,int]:
    if gcd(u, obs.m) != 1:
        raise ValueError('unit scalar required')
    return {s:(u * code.get(s, 0)) % obs.codes[s] for s in obs.active}


def canonical_zero_code(obs: CosetObserver, code: dict[int,int]) -> tuple[int,...]:
    """Canonical representative of the unit orbit (not an additive chart)."""
    return min(tuple(u * code.get(s,0) % obs.codes[s] for s in obs.active)
               for u in units(obs.m))


def zero_class_count(obs: CosetObserver) -> int:
    """Burnside on the *attained* mixed-modulus image (not the full ambient R^n)."""
    fixed_sum = sum(prod(gcd(d,u-1) for d in obs.codes) for u in units(obs.m))
    assert fixed_sum % len(units(obs.m)) == 0
    return fixed_sum // len(units(obs.m))


def zero_class_bits(obs: CosetObserver) -> int:
    return (zero_class_count(obs)-1).bit_length()


def prime_power(m: int) -> tuple[int,int]:
    """Return (p,b) when m=p**b with p prime; reject other moduli."""
    if m < 2:
        raise ValueError('modulus must be >=2')
    for p in range(2, int(m**0.5)+1):
        if m % p == 0:
            b, q = 0, m
            while q%p==0:
                b+=1; q//=p
            if q != 1:
                raise ValueError('single prime power required')
            return p,b
    return m,1


def valuation(x: int, p: int, b: int) -> int:
    x %= p**b
    if x==0:
        return b
    s=0
    while x%p==0:
        s+=1; x//=p
    return s


@dataclass(frozen=True)
class NullCertificate:
    modulus: int
    dimension: int
    generators: tuple[tuple[int,...],...]
    pivot: int | None
    valuation: int
    ratios: tuple[int,...]

    def evaluates_zero(self, test: Iterable[int]) -> bool:
        """A basis-free membership test in the certified zero submodule."""
        z=tuple(int(x)%self.modulus for x in test)
        if len(z)!=self.dimension:
            raise ValueError('probe arity mismatch')
        if self.pivot is None:
            return True
        h=(z[self.pivot] + sum(z[i]*self.ratios[i]
            for i in range(self.dimension) if i!=self.pivot)) % self.modulus
        p,b=prime_power(self.modulus)
        return h%(p**(b-self.valuation))==0

    def decompose(self, test: Iterable[int]) -> tuple[int,...] | None:
        """Return generator coefficients reconstructing a dark test, else None."""
        c=tuple(int(x)%self.modulus for x in test)
        if len(c)!=self.dimension:
            raise ValueError('probe arity mismatch')
        if self.pivot is None:
            return c
        j=self.pivot
        h=(c[j]+sum(c[i]*self.ratios[i]
                    for i in range(self.dimension) if i!=j))%self.modulus
        p,b=prime_power(self.modulus)
        step=p**(b-self.valuation)
        if h%step:
            return None
        coeffs=[c[i] for i in range(self.dimension) if i!=j]
        if self.valuation:
            coeffs.append(h//step)
        return tuple(coeffs)


def null_certificate(profile: Iterable[int], m: int) -> NullCertificate:
    """Over Z/p^b, find <= dimension linear generators of ALL zero tests.

    For least valuation t and pivot j, write y_i=beta_i*y_j.
    Ker(c -> c.y) = <e_i - beta_i e_j (i!=j), p^(b-t) e_j>.
    """
    p,b=prime_power(m)
    v=tuple(int(x)%m for x in profile)
    d=len(v)
    if not d:
        return NullCertificate(m, 0, (), None, b, ())
    vals=[valuation(x,p,b) for x in v]
    t=min(vals)
    if t==b:
        generators=tuple(tuple(int(i==j) for i in range(d)) for j in range(d))
        return NullCertificate(m,d,generators,None,b,tuple(0 for _ in v))
    j=vals.index(t)
    a=[x//(p**t) for x in v]
    uj=pow(a[j],-1,m)
    beta=tuple((ai*uj)%m for ai in a)
    generators=[]
    for i in range(d):
        if i==j:
            continue
        g=[0]*d
        g[i]=1
        g[j]=(-beta[i])%m
        generators.append(tuple(g))
    if t:
        g=[0]*d
        g[j]=p**(b-t)
        generators.append(tuple(g))
    return NullCertificate(m,d,tuple(generators),j,t,beta)


def probe_pullback(obs: CosetObserver,
                   coeff: Iterable[int],
                   terms: list[tuple[int,int,int]]) -> tuple[int,...]:
    """Compute T* on a Fourier test without executing T on a physical state."""
    c=tuple(coeff)
    d=1<<obs.r
    if len(c)!=d:
        raise ValueError('invalid test')
    cols=[]
    for i in range(d):
        e=tuple(int(j==i) for j in range(d))
        evolved=obs.profile_step(e, terms)
        cols.append(sum(x*y for x,y in zip(c,evolved))%obs.m)
    return tuple(cols)


def zero_signature_exhaustive(profile: Iterable[int], m: int) -> tuple[bool,...]:
    v=tuple(profile)
    return tuple(zero_probe(v,c,m) for c in product(range(m),repeat=len(v)))


if __name__ == '__main__':
    for r in range(4):
        obs=CosetObserver(max(1,r),16,0,tuple(1<<i for i in range(r)))
        print({'r':r,'value_profiles':obs.cardinality,
               'zero_profiles':zero_class_count(obs),
               'minimum_zero_bits':zero_class_bits(obs)})


def probe_pullback_fast(obs: CosetObserver,
                        coeff: Iterable[int],
                        terms: list[tuple[int,int,int]]) -> tuple[int,...]:
    """O(terms*2^r) exact adjoint action on a character test."""
    c=tuple(coeff)
    d=1<<obs.r
    if len(c)!=d:
        raise ValueError('invalid test')
    ps=[0]*d
    from wave_coset import modes, sign
    ps=modes(obs.phase_basis)
    result=[0]*d
    for weight,a,h in terms:
        a_index=obs.phase_index(a)
        for s in range(d):
            t=s^a_index
            result[s] += weight*c[t]*sign((obs.q^ps[s])&h)
    return tuple(x%obs.m for x in result)


def pullback_program(obs:CosetObserver,coeff:Iterable[int],rounds:list[list[tuple[int,int,int]]]):
    c=tuple(coeff)
    for terms in reversed(rounds):
        c=probe_pullback_fast(obs,c,terms)
    return c


def zero_source_classes(obs:CosetObserver,coeff:Iterable[int],rounds:list[list[tuple[int,int,int]]]):
    """Find every initial impulse projection whose final requested test is dark.

    In an r-dimensional phase grammar, each fiber contains 2^(k-r) physical
    locations. This solves a *full 2^k-input search* without enumerating inputs.
    """
    from wave_coset import sign
    c=pullback_program(obs,coeff,rounds)
    waves=tuple(sum(z*sign(s&y) for s,z in enumerate(c))%obs.m
                for y in range(1<<obs.r))
    zero=tuple(y for y,v in enumerate(waves) if v==0)
    return {'pulled_back_test':c,'per_coset_residues':waves,'zero_coset_indices':zero,
            'physical_dark_count':len(zero)*(1<<(obs.k-obs.r))}


def find_physical_representative(obs:CosetObserver,y:int)->int:
    """One GF(2) linear solve for pi(x)=y, using only the r phase generators."""
    if not 0<=y<(1<<obs.r):
        raise ValueError('invalid projection')
    basis={}
    for bit in range(obs.k):
        v=obs.project(1<<bit)
        x=1<<bit
        while v:
            pivot=1<<(v.bit_length()-1)
            if pivot in basis:
                v ^= basis[pivot][0]
                x ^= basis[pivot][1]
            else:
                basis[pivot]=(v,x)
                break
    v=y
    x=0
    while v:
        pivot=1<<(v.bit_length()-1)
        if pivot not in basis:
            raise ValueError('phase masks did not span receiver projection')
        v ^= basis[pivot][0]
        x ^= basis[pivot][1]
    assert obs.project(x)==y
    return x


def projection_kernel_basis(obs:CosetObserver) -> tuple[int,...]:
    """GF(2) basis of all physical shifts invisible to the phase projection."""
    from wave_coset import independent
    ker=[]
    for bit in range(obs.k):
        z=(1<<bit)^find_physical_representative(obs,obs.project(1<<bit))
        if z:
            ker.append(z)
    assert len(ker)==obs.k-obs.r
    assert independent(ker)
    assert all(obs.project(z)==0 for z in ker)
    return tuple(ker)


def dark_affine_fibers(obs:CosetObserver,coeff:Iterable[int],rounds:list[list[tuple[int,int,int]]]):
    """Return a compact, exact description of ALL dark initial impulse states."""
    info=zero_source_classes(obs,coeff,rounds)
    ker=projection_kernel_basis(obs)
    return {'particular_solutions':tuple((y,find_physical_representative(obs,y))
                                         for y in info['zero_coset_indices']),
            'common_kernel_basis':ker,
            'affine_dimension':len(ker),
            'total_dark_locations':info['physical_dark_count']}
