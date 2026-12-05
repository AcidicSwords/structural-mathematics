"""Exact inverse phase acceptance intervals on a nested dyadic ladder.

Uses the real relative-error specification, not the host's rounded integer
phase convention. Does not construct a reversible selector or price rotations.
"""
from collections import Counter
from math import isqrt

N=3133452
E=1<<24


def interval(x,L):
    if not 1<=x<=N or L<0:raise ValueError('invalid input or lattice width')
    D=1<<L; den=x*E*E
    a=(D*(E-1))**2; b=(D*(E+1))**2
    lo=isqrt(a//den)
    if lo*lo*den<a:lo+=1
    hi=isqrt(b//den)
    # Use the positive unwrapped lift; x=1 may select one full turn.
    return lo,hi


def select(x,L=34):
    lo,hi=interval(x,L)
    if hi<lo:return None
    # The largest shift k for which the interval contains a multiple of 2^k
    # is the highest differing bit of lo-1 and hi. Clamp at the base width
    # (the phase is modulo one turn).
    k=min(L,((lo-1)^hi).bit_length()-1) if lo else L
    p=(hi>>k)<<k
    assert lo<=p<=hi
    return p,k


def check():
    hist=Counter();worst_bits=0
    for x in range(1,N+1):
        p,k=select(x);l=34-k
        assert ((1<<34)*(E-1))**2<=p*p*x*E*E<=((1<<34)*(E+1))**2
        hist[l]+=1
        if l:
            # The next coarser interval contains no feasible positive lift.
            a,b=interval(x,l-1); assert a>b
        worst_bits=max(worst_bits,l)
    assert worst_bits==34
    witness=3123455
    assert interval(witness,33)[0]>interval(witness,33)[1]
    print('legal inputs',sum(hist.values()),'minimum uniform dyadic width',worst_bits)
    print('33-bit breaker',witness,interval(witness,33),'34-bit interval',interval(witness,34))
    print('per-input minimum widths',dict(sorted(hist.items())))

if __name__=='__main__':check()
