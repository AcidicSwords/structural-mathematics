"""Exact signed-wave coset observer, with sharp modular moment chart.

An arbitrary state has 2**k amplitudes modulo m, but admissible Z phase
masks lie in a binary subgroup H of rank r.  One requested Walsh character q,
with all future sequences of X shifts and Z phases in H, is represented by a
sharp moment chart on r binary variables.  No Fourier inverse or floating point.

The phase basis is specified by r linearly independent k-bit masks.  Actions
are sums of ordered Z_a X_h with a in H and integer weights.
"""
from __future__ import annotations
from dataclasses import dataclass
from itertools import combinations
from math import gcd, comb, log2
from random import Random


def sign(z:int)->int:
    return -1 if (z.bit_count()&1) else 1


def independent(masks:list[int])->bool:
    basis={}
    for v in masks:
        x=v
        while x:
            bit=x.bit_length()-1
            if bit in basis: x ^= basis[bit]
            else:
                basis[bit]=x
                break
        else: return False
    return True


def modes(masks:tuple[int,...])->list[int]:
    out=[0]*(1<<len(masks))
    for i in range(1,len(out)):
        b=i & -i
        out[i]=out[i^b]^masks[b.bit_length()-1]
    return out


@dataclass(frozen=True)
class CosetObserver:
    k:int
    m:int
    q:int
    phase_basis:tuple[int,...]

    def __post_init__(self):
        if self.k<0 or self.m<2 or not (0<=self.q<(1<<self.k)):
            raise ValueError('k>=0, modulus>=2, and q a k-bit address')
        if any(v<0 or v>=(1<<self.k) for v in self.phase_basis) or not independent(list(self.phase_basis)):
            raise ValueError('phase masks must be independent k-bit vectors')

    @property
    def r(self)->int: return len(self.phase_basis)

    @property
    def n(self)->int: return 1<<self.k

    @property
    def codes(self)->tuple[int,...]:
        return tuple(self.m//gcd(self.m,1<<s.bit_count()) for s in range(1<<self.r))

    @property
    def active(self)->tuple[int,...]:
        return tuple(s for s in range(1<<self.r) if self.codes[s]>1)

    @property
    def cardinality(self)->int:
        ans=1
        for d in self.codes: ans*=d
        return ans

    @property
    def ideal_bits(self)->float:
        return sum(log2(d) for d in self.codes)

    def project(self, x:int)->int:
        if x<0 or x>=self.n: raise ValueError('invalid physical address')
        return sum((1<<i) for i,a in enumerate(self.phase_basis) if ((a&x).bit_count()&1))

    def phase_index(self,a:int)->int:
        try: return modes(self.phase_basis).index(a)
        except ValueError: raise ValueError('phase mask outside admitted subgroup H') from None

    def normalize(self,c:dict[int,int])->dict[int,int]:
        return {s:c.get(s,0)%self.codes[s] for s in self.active}

    def impulse(self,x:int,weight:int=1)->dict[int,int]:
        y=self.project(x)
        z=weight*sign(self.q&x)
        return {s:(z if (s&y)==s else 0)%self.codes[s] for s in self.active}

    def from_dense(self, v:list[int])->dict[int,int]:
        if len(v)!=self.n: raise ValueError('invalid vector size')
        u=[0]*(1<<self.r)
        for x,weight in enumerate(v):
            u[self.project(x)] += sign(self.q&x)*weight
        return self.from_marginal(u)

    def from_marginal(self,u:list[int])->dict[int,int]:
        if len(u)!=(1<<self.r): raise ValueError('invalid marginal size')
        out={}
        for s in self.active:
            out[s]=(sum(u[y] for y in range(len(u)) if (s&y)==s)%self.codes[s])
        return out

    def character(self,c:dict[int,int],t:int=0)->int:
        if t<0 or t>=(1<<self.r): raise ValueError('invalid coset query')
        return sum((-2)**s.bit_count()*c.get(s,0) for s in self.active if (s&t)==s)%self.m

    def full_profile(self,c:dict[int,int])->tuple[int,...]:
        return tuple(self.character(c,t) for t in range(1<<self.r))

    def shift(self,c:dict[int,int], h:int)->dict[int,int]:
        hproj=self.project(h)
        factor=sign(self.q&h)
        out={}
        for s in self.active:
            flipped=s&hproj
            fixed=s^flipped
            total=0
            u=flipped
            while True:
                total += sign(u)*c.get(fixed|u,0)
                if u==0: break
                u=(u-1)&flipped
            out[s]=(factor*total)%self.codes[s]
        return out

    def phase(self,c:dict[int,int],a:int)->dict[int,int]:
        t=self.phase_index(a)
        out={}
        for s in self.active:
            free=t&~s
            total=0
            u=free
            while True:
                inp=s|u
                total += (-2)**u.bit_count()*c.get(inp,0)
                if u==0: break
                u=(u-1)&free
            out[s]=(sign(t&s)*total)%self.codes[s]
        return out

    def step(self,c:dict[int,int],options:list[tuple[int,int,int]])->dict[int,int]:
        ans={s:0 for s in self.active}
        for weight,a,h in options:
            if weight%self.m==0: continue
            shifted=self.shift(c,h)
            phased=self.phase(shifted,a)
            for s in self.active:
                ans[s]=(ans[s]+weight*phased[s])%self.codes[s]
        return ans

    def profile_step(self,profile:tuple[int,...],options:list[tuple[int,int,int]])->tuple[int,...]:
        """Independent 2^r-output oracle, not using any presence moments."""
        ps=modes(self.phase_basis)
        ret=[]
        for t in range(1<<self.r):
            qmode=self.q^ps[t]
            acc=0
            for w,a,h in options:
                src=t^self.phase_index(a)
                acc+=w*sign((qmode^a)&h)*profile[src]
            ret.append(acc%self.m)
        return tuple(ret)

    def direct_character(self,v:list[int],t:int=0)->int:
        mask=self.q^modes(self.phase_basis)[t]
        return sum(sign(mask&x)*z for x,z in enumerate(v))%self.m


def physical_step(v:list[int],options:list[tuple[int,int,int]],m:int)->list[int]:
    n=len(v)
    return [sum(w*sign(a&x)*v[x^h] for w,a,h in options)%m for x in range(n)]


def puzzle(seed:int=20261204,k:int=20,r:int=3,T:int=72,m:int=16):
    rng=Random(seed)
    # Deliberately non-coordinate phase generators to exercise a genuine linear map.
    if (k,r)==(20,3):
        basis=(0b10100000100010110001,0b00100110000000101100,0b01000010100001010010)
    else:
        basis=[]
        while len(basis)<r:
            a=rng.randrange(1,1<<k)
            if independent(basis+[a]): basis.append(a)
        basis=tuple(basis)
    q=rng.randrange(1<<k)
    obs=CosetObserver(k,m,q,tuple(basis))
    ps=modes(obs.phase_basis)
    rounds=[]
    for j in range(T):
        # One unmarked choice plus two 2-adic-costly interventions.
        a1=ps[rng.randrange(1<<r)];a2=ps[rng.randrange(1<<r)]
        h1=rng.randrange(1<<k);h2=rng.randrange(1<<k)
        rounds.append([(1,0,0),(2,a1,h1),(-2,a2,h2)])
    return obs,rounds


def enumerate_paths_exact(obs:CosetObserver,rounds:list[list[tuple[int,int,int]]],x0:int=0):
    """Reference signed sum by enumerating only nonzero paths mod 2^b;
    intended for <=100 rounds at modulus 16 and three options each.
    This is independent of coset projection and moment code.
    """
    m=obs.m
    if m&(m-1): raise ValueError('only a power-of-two modulus permits this truncation')
    b=m.bit_length()-1
    selected=[(1,0,0)] # (integer weight, accumulated XOR shift, sign parity)
    for choices in rounds:
        if choices[0]!=(1,0,0): raise ValueError('expected identity as first option')
        new=selected.copy()
        for w,a,h in choices[1:]:
            for weight,pos,phaseparity in selected:
                nw=weight*w
                if nw%m==0: continue
                nx=pos^h
                np=phaseparity^((a&(x0^nx)).bit_count()&1)
                new.append((nw,nx,np))
        selected=new
    value=sum(w*sign(phaseparity)*sign(obs.q&(x0^pos)) for w,pos,phaseparity in selected)%m
    return value,len(selected)


def puzzle_solve(obs:CosetObserver,rounds:list[list[tuple[int,int,int]]],x0:int=0):
    c=obs.impulse(x0)
    p=obs.full_profile(c)
    for step in rounds:
        c=obs.step(c,step)
        p=obs.profile_step(p,step)
        assert obs.full_profile(c)==p
    return obs.character(c),c,p

if __name__=='__main__':
    ob,rs=puzzle()
    v,c,p=puzzle_solve(ob,rs)
    print({'goal':v,'k':ob.k,'r':ob.r,'modulus':ob.m,'bits':ob.ideal_bits,'rounds':len(rs),'puzzle_count':len(rs),'answer':v})