"""Direct receiver-sufficient return compilation without the full return algebra.

All arithmetic is exact in R = Z/(p**e). Source: nominal dxd matrices A_a,
common port B:d×r, and correlated error labels C_j:r×d. A lawful return
letter is H_(j,w)=C_j A_w B; a word w is a chronological nominal word.

We acquire two d-dimensional source-generated *residue* modules, never NB,
C_j NB, or the full ambient operator orbit:
  Mplus  = < {A_a, BC_j}^* B b >,
  Mminus = < c C_j {A_a, BC_l}^* : j >.
Then S = <b, C_j Mplus> and R = <c, Mminus B> are exactly the suffix and
prefix modules for the scalar return series. Closure is verified on every
retained actual-word tag. Finite modular HNF membership keeps p-adic digits.

The produced canonical (possibly redundant) code is x HNF([S | modulus*I])
mod modulus. The model executes any return letter from this code, even if
its matrix is never individually included in an acquired alphabet.
"""
from __future__ import annotations
from dataclasses import dataclass
from math import prod
from sympy import Matrix, Rational, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form
from sympy.polys.domains import ZZ
from port_return_compiler import vp, prime


def _mod_entry(z, m: int):
    z=Rational(z)
    d=int(z.q)
    if __import__('math').gcd(d,m)!=1:
        raise ValueError(f'denominator noninvertible modulo {m}: {z}')
    return int(z.p)*pow(d,-1,m)%m


def reduce_matrix(M:Matrix,m:int)->Matrix:
    return M.applyfunc(lambda z:_mod_entry(z,m))


def mod_matrix(M:Matrix,m:int)->Matrix:
    return M.applyfunc(lambda x:int(x)%m)


def column_hnf(generators:list[Matrix],d:int,m:int)->Matrix:
    assert all(g.shape==(d,1) for g in generators)
    return hermite_normal_form(Matrix.hstack(*(generators+[m*eye(d)])))


def inside_lattice(hnf:Matrix,v:Matrix):
    if v.shape!=(hnf.rows,1):raise ValueError('wrong HNF vector shape')
    coefficients=hnf.inv()*v
    return all(z.q==1 for z in coefficients)


@dataclass(frozen=True)
class Actual:
    steps: tuple[int,...]  # augmented operators, in left-to-right product order
    vector: Matrix
    first_port: int | None = None  # seed c*C_j, only on Mminus


class ResidueOrbit:
    def __init__(self,seed:list[Actual],actions:list[Matrix],m:int,side:str):
        if side not in ('left','right'):raise ValueError('bad action side')
        if not actions:raise ValueError('empty action grammar')
        d=actions[0].rows
        if any(a.shape!=(d,d) for a in actions):raise ValueError('bad action shape')
        self.d,self.m,self.side,self.actions=d,m,side,tuple(actions)
        self.generators:list[Actual]=[]
        self._hnf=column_hnf([],d,m)
        self.expanded=0
        queue=[]
        for item in seed:
            self.add(item,queue)
        while queue:
            item=queue.pop(0)
            self.expanded+=1
            for i,a in enumerate(actions):
                if side=='left':
                    v=mod_matrix(a*item.vector,m)
                    steps=(i,)+item.steps
                else:
                    v=mod_matrix((item.vector.T*a).T,m)
                    steps=item.steps+(i,)
                self.add(Actual(steps,v,item.first_port),queue)
        assert self.certify()

    def add(self,item:Actual,queue:list):
        v=item.vector
        if v.shape!=(self.d,1):raise ValueError('wrong seed shape')
        if inside_lattice(self._hnf,v):return False
        self.generators.append(item)
        self._hnf=column_hnf([q.vector for q in self.generators],self.d,self.m)
        queue.append(item)
        return True

    def certify(self):
        return all(inside_lattice(self._hnf,mod_matrix(a*g.vector,self.m) if self.side=='left' else mod_matrix((g.vector.T*a).T,self.m)) for a in self.actions for g in self.generators)


class ActualModule:
    def __init__(self,d:int,m:int):
        self.d,self.m=d,m
        self.generators:list[Actual]=[]
        self._hnf=column_hnf([],d,m)
    def add(self,item:Actual):
        if inside_lattice(self._hnf,item.vector):return False
        self.generators.append(item)
        self._hnf=column_hnf([q.vector for q in self.generators],self.d,self.m)
        return True
    def contains(self,v:Matrix):return inside_lattice(self._hnf,mod_matrix(v,self.m))
    @property
    def hnf(self):return self._hnf


def decode_steps(initial_port:int,steps:tuple[int,...],n_nominal:int):
    """Actual return letters (label, nominal word) in physical product order."""
    letters=[]
    current=initial_port
    word=[]
    for z in steps:
        if z<n_nominal:word.append(z)
        else:
            letters.append((current,tuple(word)))
            current=z-n_nominal
            word=[]
    letters.append((current,tuple(word)))
    return tuple(letters)


def nominal_word(A,word):
    result=eye(A[0].rows)
    for a in word:result=result*A[a]
    return result


def return_word(A,B,C,letters):
    result=eye(B.cols)
    for j,w in letters:
        result=result*C[j]*nominal_word(A,w)*B
    return result


class ReceiverReturn:
    def __init__(self,A:list[Matrix],B:Matrix,C:list[Matrix],c:Matrix,b:Matrix,p:int,precision:int,strengths=None):
        if not prime(p) or precision<1:raise ValueError('invalid prime/precision')
        m=p**precision
        if not A or not C or B.cols<1:raise ValueError('empty source/error labels')
        d,r=B.shape
        if any(x.shape!=(d,d) for x in A) or any(x.shape!=(r,d) for x in C) or c.shape!=(1,r) or b.shape!=(r,1):
            raise ValueError('source dimension mismatch')
        strengths=[0]*len(C) if strengths is None else list(strengths)
        if len(strengths)!=len(C) or any(type(v)!=int for v in strengths):raise ValueError('strength labels')
        C=[p**x*M if x>=0 else Rational(1,p**(-x))*M for x,M in zip(strengths,C)]
        for x in list(A)+list(C)+[B,c,b]:
            if any(vp(z,p)<0 for z in x):
                raise ValueError('source entries must be prime-local integral (no unbounded denominators)')
        self.p,self.precision,self.m=p,precision,m
        self.d,self.r=d,r
        self.A=tuple(reduce_matrix(x,m) for x in A)
        self.B=reduce_matrix(B,m)
        self.C=tuple(reduce_matrix(x,m) for x in C)
        self.c=reduce_matrix(c,m);self.b=reduce_matrix(b,m)
        # Every augmented source letter is whole, including coupled B*C_j.
        self.actions=list(self.A)+[mod_matrix(self.B*J,m) for J in self.C]
        self.n_nominal=len(self.A)
        self.plus=ResidueOrbit([Actual((),mod_matrix(self.B*self.b,m))],self.actions,m,'left')
        left_seeds=[Actual((),mod_matrix((self.c*J).T,m),j) for j,J in enumerate(self.C)]
        self.minus=ResidueOrbit(left_seeds,self.actions,m,'right')
        self.suffix=ActualModule(r,m)
        self.prefix=ActualModule(r,m)
        self.suffix.add(Actual((),self.b))
        self.prefix.add(Actual((),self.c.T))
        for j,J in enumerate(self.C):
            for v in self.plus.generators:
                self.suffix.add(Actual(v.steps,mod_matrix(J*v.vector,m),j))
        for v in self.minus.generators:
            self.prefix.add(Actual(v.steps,mod_matrix(self.B.T*v.vector,m),v.first_port))
        self.S=self.suffix.hnf
        self.Sinv=self.S.inv()
        self.BS=mod_matrix(self.B*self.S,m)
        self.out_coeffs=self._coords(self.b)
        self.initial_code=mod_matrix(self.c*self.S,m)
        self._verify()

    def _coords(self,x):
        z=self.Sinv*mod_matrix(x,self.m)
        if any(q.q!=1 for q in z):raise AssertionError('representation not closed')
        return z

    def _verify(self):
        # Source-closed d-space implies all future return images preserve S.
        assert self.plus.certify() and self.minus.certify()
        for g in self.suffix.generators:
            assert inside_lattice(self.plus._hnf,mod_matrix(self.B*g.vector,self.m))
        for u in self.plus.generators:
            for j,J in enumerate(self.C):
                assert self.suffix.contains(J*u.vector)
        for g in self.prefix.generators:
            assert self.prefix.contains(g.vector)
        for g in self.suffix.generators:
            word=self.suffix_word(g)
            assert mod_matrix(return_word(self.A,self.B,self.C,word)*self.b,self.m)==g.vector
        for g in self.prefix.generators:
            word=self.prefix_word(g)
            assert mod_matrix((self.c*return_word(self.A,self.B,self.C,word)).T,self.m)==g.vector
        # Note: basis HNF encodes all consequences even if it includes
        # columns m e_i, which are zero modulo m.
        assert all(z.q==1 for z in self.out_coeffs)

    def suffix_word(self,tag:Actual):
        if tag.first_port is None:return ()
        return decode_steps(tag.first_port,tag.steps,self.n_nominal)

    def prefix_word(self,tag:Actual):
        return self.suffix_word(tag)

    def return_matrix(self,j,nominal_word_tag):
        if not 0<=j<len(self.C):raise ValueError('unknown port label')
        if any(not 0<=a<len(self.A) for a in nominal_word_tag):raise ValueError('unknown nominal letter')
        M=self.BS
        for a in reversed(nominal_word_tag):M=mod_matrix(self.A[a]*M,self.m)
        # M=A_w B S, so this never constructs/acquires the full return algebra.
        Y=mod_matrix(self.C[j]*M,self.m)
        D=self._coords(Y)
        return mod_matrix(D,self.m)

    def step(self,z,j,nominal_word_tag):
        if z.shape!=(1,self.r):raise ValueError('code width')
        return mod_matrix(z*self.return_matrix(j,nominal_word_tag),self.m)

    def eval(self,letters):
        z=self.initial_code
        for j,w in letters:z=self.step(z,j,w)
        return int((z*self.out_coeffs)[0])%self.m

    def ambient_eval(self,letters):
        return int((self.c*return_word(self.A,self.B,self.C,letters)*self.b)[0])%self.m

    def suffix_count(self):
        # Faithful pairing for arbitrary *port-row* states, not just reachable words.
        # |S| = m^r / det(HNF([suffix,m I])). Distinct row observations have
        # exactly this cardinality by finite-ring duality.
        index=int(self.S.det())
        assert self.m**self.r%index==0
        return self.m**self.r//index

    def reachable_profile(self):
        # Additive closure of actual prefix rows, not claiming each linear
        # combination is itself an attainable single source word.
        E=Matrix(len(self.prefix.generators),len(self.suffix.generators),
            lambda i,j:(self.prefix.generators[i].vector.T*self.suffix.generators[j].vector)[0]%self.m)
        if E.rows==0 or E.cols==0:return {'size':1,'smith_valuations':[]}
        D=smith_normal_form(E,domain=ZZ)
        vals=[]
        for i in range(min(D.shape)):
            z=int(D[i,i]);v=self.precision if z==0 else min(int(vp(z,self.p)),self.precision)
            if v<self.precision:vals.append(v)
        return {'size':self.p**sum(self.precision-v for v in vals),'smith_valuations':vals}

    def missing_suffix(self,candidate:list[Matrix]):
        """Exact state and *actual* future word separating a proposed code.

        State x lies in annihilator(candidate) modulo m but not annihilator(S).
        Returns None iff candidate and true S induce the same full-code
        observation on all physical port rows. Does not rely on enumerating x.
        """
        q=[reduce_matrix(x,self.m) for x in candidate]
        if any(v.shape!=(self.r,1) for v in q):raise ValueError('wrong proposed receiver type')
        H=column_hnf(q,self.r,self.m)
        dual=self.m*H.inv()
        assert all(z.q==1 for z in dual)
        for tag in self.suffix.generators:
            for i in range(self.r):
                x=mod_matrix(dual.row(i),self.m)
                val=int((x*tag.vector)[0])%self.m
                if val!=0:
                    word=self.suffix_word(tag)
                    assert all(int((x*v)[0])%self.m==0 for v in q)
                    assert val==int((x*return_word(self.A,self.B,self.C,word)*self.b)[0])%self.m
                    return {'port_row':tuple(map(int,list(x))),'actual_return_word':word,
                            'result':val,'false_claim':'candidate merges the zero state with port_row'}
        return None

    def summary(self):
        return {'p':self.p,'precision':self.precision,'ambient_dimension':self.d,
                'port_dimension':self.r,'plus_actual_tags':len(self.plus.generators),
                'minus_actual_tags':len(self.minus.generators),
                'suffix_actual_tags':len(self.suffix.generators),
                'prefix_actual_tags':len(self.prefix.generators),
                'plus_expansions':self.plus.expanded,'minus_expansions':self.minus.expanded,
                'all_port_state_profiles':self.suffix_count(),
                'additive_reachable_profiles':self.reachable_profile(),
                'initial_code':tuple(int(v) for v in self.initial_code),
                'code_hnf':self.S.tolist()}


# Uniform prime-local acquisition: one actual-word chart, all precision levels.
# This uses the existing FI.02 exact p-local basis update, but only on
# receiver-source VECTOR modules; it never acquires the full P=NB or H_j.
class UniformReceiver:
    """One source-derived Z_(p) receiver chart reused at every p-adic precision.

    All input entries and all whole operators A_a, B*C_j are p-integral.
    The retained vectors are *actual words*, not rationally fabricated basis
    elements. A distinct later word can replace an older vector if the word
    changes its p-adic valuation without increasing rational dimension.
    """
    def __init__(self,A:list[Matrix],B:Matrix,C:list[Matrix],c:Matrix,b:Matrix,p:int):
        from port_return_compiler import LocalBasis, Tagged
        if not prime(p) or not A or not C or B.cols<1:raise ValueError('invalid source')
        d,r=B.shape
        if any(x.shape!=(d,d) for x in A) or any(x.shape!=(r,d) for x in C) or c.shape!=(1,r) or b.shape!=(r,1):
            raise ValueError('source dimensions')
        if any(vp(z,p)<0 for mat in list(A)+list(C)+[B,c,b] for z in mat):
            raise ValueError('non-integral source coefficient')
        self.p,self.d,self.r=p,d,r
        self.A,self.B,self.C,self.c,self.b=tuple(A),B,tuple(C),c,b
        self.actions=tuple(A)+tuple(B*j for j in C)
        self.plus=LocalBasis(p,d,1)
        self.minus=LocalBasis(p,d,1)
        self.plus.insert(Tagged((),B*b))
        for j,J in enumerate(C):self.minus.insert(Tagged((),(c*J).T,(j,)))
        self.plus_changes=self._close(self.plus,self.actions,'col')
        self.minus_changes=self._close(self.minus,tuple(a.T for a in self.actions),'row')
        self.suffix=LocalBasis(p,r,1)
        self.prefix=LocalBasis(p,r,1)
        self.suffix.insert(Tagged((),b))
        self.prefix.insert(Tagged((),c.T))
        for j,J in enumerate(C):
            for v in self.plus.basis:
                self.suffix.insert(Tagged(v.word,J*v.matrix,(j,)))
        for v in self.minus.basis:
            self.prefix.insert(Tagged(v.word,B.T*v.matrix,v.provenance))
        self.hankel=Matrix(len(self.prefix.basis),len(self.suffix.basis),
                lambda i,j:(self.prefix.basis[i].matrix.T*self.suffix.basis[j].matrix)[0])
        self.suffix_matrix=Matrix.hstack(*(v.matrix for v in self.suffix.basis)) if self.suffix.basis else Matrix.zeros(r,0)
        self.checked=(self.plus.closure_certificate(self.actions,'left')[0] and
                      self.minus.closure_certificate(tuple(a.T for a in self.actions),'left')[0])
        assert self.checked

    @staticmethod
    def _close(basis,actions,side):
        from port_return_compiler import Tagged
        changes=0
        while True:
            old=tuple(basis.basis)
            for item in old:
                for a,M in enumerate(actions):
                    word=(a,)+item.word if side=='col' else item.word+(a,)
                    status=basis.insert(Tagged(word,M*item.matrix,item.provenance))
                    if status!='redundant':changes+=1
            if basis.closure_certificate(actions,'left')[0]:break
            if len(basis.basis)>basis.rows:
                raise AssertionError('prime-local free submodule exceeded ambient rank')
        return changes

    def at_precision(self,e:int):
        from port_return_compiler import prime_local_profile_cardinality
        if e<1:raise ValueError('positive precision required')
        full=prime_local_profile_cardinality(self.suffix_matrix.T,self.p,e)
        reach=prime_local_profile_cardinality(self.hankel,self.p,e)
        return {'precision':e,'full_port_state_profiles':full['profile_cardinality'],
                'additive_reachable_profiles':reach['profile_cardinality'],
                'suffix_smith_valuations':full['smith_valuations'],
                'hankel_smith_valuations':reach['smith_valuations']}

    def summary(self):
        return {'source_dimension':self.d,'port_dimension':self.r,
                'plus_actual_tags':len(self.plus.basis),'minus_actual_tags':len(self.minus.basis),
                'suffix_actual_tags':len(self.suffix.basis),'prefix_actual_tags':len(self.prefix.basis),
                'prime_local_basis_changes':(self.plus_changes,self.minus_changes),
                'right_and_left_generator_closure':self.checked}