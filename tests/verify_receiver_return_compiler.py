"""Independent exact tests of source-directed modular FI.02 receiver acquisition.

Small cases use complete nominal-matrix semigroup enumeration and additive
closures of suffix/prefix vectors, not the HNF producer under test.
"""
from __future__ import annotations
from collections import deque
from itertools import product
from pathlib import Path
from random import Random
import json,sys
from sympy import Matrix,eye,zeros,diag,Rational
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from receiver_return_compiler import (ReceiverReturn,UniformReceiver,mod_matrix,reduce_matrix,
    return_word,nominal_word,column_hnf,inside_lattice,decode_steps)


def key(m):return tuple(map(int,m))
def semigroup(A,m,cap=2000):
    """Complete finite nominal matrix semigroup, exhaustive independent oracle."""
    start=eye(A[0].rows)
    known={key(start):start}
    queue=deque([start])
    while queue:
        u=queue.popleft()
        for a in A:
            v=mod_matrix(u*a,m)
            t=key(v)
            if t not in known:
                known[t]=v;queue.append(v)
                if len(known)>cap:raise RuntimeError('reference orbit too large')
    return list(known.values())


def add_closed(seeds,m):
    """Enumerate all linear combinations of given residue vectors independently."""
    if not seeds:raise ValueError('requires shape seed')
    n=len(key(seeds[0]))
    values={(0,)*n}
    for v in seeds:
        t=key(mod_matrix(v,m))
        new=set()
        for x in values:
            for a in range(m):new.add(tuple((x[i]+a*t[i])%m for i in range(n)))
        values=new
    return values


def full_receiver_reference(A,B,C,c,b,m):
    """Explicit all nominal matrices and all distinct H_(j,w) reduced mod m."""
    nominal=semigroup(A,m)
    Hs={key(mod_matrix(J*N*B,m)):mod_matrix(J*N*B,m) for N in nominal for J in C}
    Hs=list(Hs.values())
    cols={key(b)}
    queue=deque([b])
    while queue:
        u=queue.popleft()
        for h in Hs:
            v=mod_matrix(h*u,m)
            if key(v) not in cols:
                cols.add(key(v));queue.append(v)
    rows={key(c)}
    queue=deque([c])
    while queue:
        u=queue.popleft()
        for h in Hs:
            v=mod_matrix(u*h,m)
            if key(v) not in rows:
                rows.add(key(v));queue.append(v)
    return add_closed([Matrix(list(x)) for x in cols],m),add_closed([Matrix(list(x)) for x in rows],m),len(nominal),len(Hs)


def assert_source_tags(result):
    for t in result.suffix.generators:
        w=result.suffix_word(t)
        assert mod_matrix(return_word(result.A,result.B,result.C,w)*result.b,result.m)==t.vector
    for t in result.prefix.generators:
        w=result.prefix_word(t)
        assert mod_matrix((result.c*return_word(result.A,result.B,result.C,w)).T,result.m)==t.vector


def random_cases():
    rng=Random(482033)
    records=[];cases=0;marked=0;fully_enumerated=0
    for p,e in [(2,1),(2,2),(2,3),(3,1),(3,2),(5,1)]:
      for d,r in [(2,1),(2,2),(3,2)]:
       for trial in range(5):
        m=p**e
        # Sparse nominal transitions limit the complete reference semigroup.
        if trial%2:
            AA=[Matrix(d,d,lambda i,j: (rng.randrange(-2,3) if i==j or (i+1)%d==j else 0))
                for _ in range(2)]
        else:
            AA=[Matrix(d,d,lambda i,j:rng.randrange(-1,2) if (i==j or (i+trial)%d==j) else 0)
                for _ in range(2)]
        B=Matrix(d,r,lambda i,j:rng.randrange(-2,3))
        C=[Matrix(r,d,lambda i,j:rng.randrange(-2,3)) for _ in range(2)]
        c=Matrix(1,r,lambda i,j:rng.randrange(-2,3))
        b=Matrix(r,1,lambda i,j:rng.randrange(-2,3))
        cur=ReceiverReturn(AA,B,C,c,b,p,e)
        assert cur.plus.certify() and cur.minus.certify()
        # A strict subgroup enlargement costs at least one p-adic digit.
        # There are only d*e digits in the source vector group, hence no
        # acquired actual augmented source word can be deeper than d*e.
        assert all(len(g.steps)<=d*e for g in cur.plus.generators)
        assert all(len(g.steps)<=d*e for g in cur.minus.generators)
        assert all(len(g.steps)<=d*e for g in cur.suffix.generators)
        assert all(len(g.steps)<=d*e for g in cur.prefix.generators)
        assert_source_tags(cur)
        # All requested words and code updates, independently via actual matrices.
        for t in range(9):
            letters=tuple((rng.randrange(2),tuple(rng.randrange(2) for _ in range(rng.randrange(4)))) for _ in range(t%5))
            assert cur.eval(letters)==cur.ambient_eval(letters)
            marked+=1
            # Check full q update for arbitrary row, including rows not reachable
            # from the fixed initial receiver c.
            x=Matrix(1,r,lambda i,j:rng.randrange(m))
            code=mod_matrix(x*cur.S,m)
            state=x
            for j,w in letters:
                code=cur.step(code,j,w)
                state=mod_matrix(state*return_word(cur.A,cur.B,cur.C,((j,w),)),m)
                assert code==mod_matrix(state*cur.S,m)
            assert int((code*cur.out_coeffs)[0])%m==int((state*cur.b)[0])%m
        # Enumerate every nominal operator in the compact cases. If one
        # semigroup grows beyond reference budget, continue tests with other
        # independent oracles rather than accepting an incomplete reference.
        if d<=2 or (p,e)==(2,1):
            try:
                fullS,fullR,nN,nH=full_receiver_reference(
                    [reduce_matrix(a,m) for a in AA],reduce_matrix(B,m),
                    [reduce_matrix(a,m) for a in C],reduce_matrix(c,m),reduce_matrix(b,m),m)
            except RuntimeError:
                continue
            actualS=add_closed([t.vector for t in cur.suffix.generators] or [zeros(r,1)],m)
            actualR=add_closed([t.vector for t in cur.prefix.generators] or [zeros(r,1)],m)
            assert fullS==actualS,(p,e,d,r,'S')
            assert fullR==actualR,(p,e,d,r,'R')
            assert len(fullS)==cur.suffix_count()
            fully_enumerated+=1
            if len(records)<7:
                records.append({'p':p,'precision':e,'d':d,'r':r,'nominal_ops':nN,
                     'distinct_return_letters':nH,'suffix_module_states':len(fullS),
                     'prefix_module_states':len(fullR),
                     'source_plus_words':len(cur.plus.generators)})
        cases+=1
    return {'total_cases':cases,'direct_full_state_replays':marked,
            'complete_nominal_oracle_cases':fully_enumerated,'examples':records}


def valuation_and_breaker():
    p=2;e=4;m=16
    A=[eye(2)];B=eye(2);C=[Matrix([[1,2],[2,1]])]
    c=Matrix([[1,0]]);b=Matrix([1,0])
    cur=ReceiverReturn(A,B,C,c,b,p,e)
    assert cur.suffix_count()==128
    assert cur.reachable_profile()['size']==64
    assert cur.reachable_profile()['smith_valuations']==[0,2]
    # Incorrect proposed receiver replaces a 2-adic column by a coarser 4e_1.
    proposed=[b,Matrix([0,4])]
    bad=cur.missing_suffix(proposed)
    assert bad and bad['actual_return_word']==((0,()),) and bad['result']==8
    state=Matrix(1,2,list(bad['port_row']))
    assert (state*b)[0]%16==0
    assert (state*proposed[1])[0]%16==0
    assert (state*C[0]*b)[0]%16==8
    # Exact future-behavior quotient on all 256 physical port rows.
    # Iterate the one return until no new suffix detector can appear.
    future_cols=[]
    val=b
    for _ in range(12):
        future_cols.append(val)
        val=mod_matrix(C[0]*val,m)
    observed={}
    for x0,x1 in product(range(m),repeat=2):
        row=Matrix([[x0,x1]])
        profile=tuple(int((row*v)[0])%m for v in future_cols)
        code=tuple(map(int,mod_matrix(row*cur.S,m)))
        if code in observed:assert observed[code]==profile
        else:observed[code]=profile
    assert len(observed)==128
    # Every profile is distinct; no smaller exact behavioral state exists
    # on the complete port-row domain at this precision.
    assert len(set(observed.values()))==128
    # Reachable row *linear span* has 128 source rows but 64 profiles;
    # it is not asserted that each linear combination is a single word.
    all_R=add_closed([v.vector for v in cur.prefix.generators],m)
    assert len(all_R)==128
    reached_profiles={tuple(int((Matrix(1,2,list(x))*v)[0])%m for v in future_cols) for x in all_R}
    assert len(reached_profiles)==64
    # More precision changes the quotient without increasing rational rank.
    sizes=[ReceiverReturn(A,B,C,c,b,p,x).suffix_count() for x in range(1,5)]
    assert sizes==[2,8,32,128]
    # The actual word [H] is a valid negative certificate at e>=3.
    assert ReceiverReturn(A,B,C,c,b,p,1).missing_suffix([b]) is None
    return {'source':'H=[[1,2],[2,1]], c=b=e0', 'receiver_hankel_smith_valuations':[0,2],
            'profile_size_on_reachable_linear_span':64,'profile_size_on_all_port_rows':128,
            'full_port_state_space':256,'suffix_size_by_precision':sizes,'missing_receiver_breaker':bad}


def hidden_noncommuting_case():
    # Only port coordinate 0 can influence scalar observer. The remaining
    # 4x4 port block and 19x19 nominal block are noncommuting.
    d=24;r=5;m=16
    A0=eye(d);A1=eye(d)
    A0[0,0]=1;A1[0,0]=3
    A0[1:5,1:5]=Matrix.diag(1,2,3,4)
    A1[1:5,1:5]=Matrix(4,4,lambda i,j:1 if j==(i+1)%4 else 0)
    A0[5:24,5:24]=Matrix.diag(*range(1,20))
    A1[5:24,5:24]=Matrix(19,19,lambda i,j:1 if j==(i+1)%19 else 0)
    assert A0*A1!=A1*A0
    B=zeros(d,r)
    for i in range(r):B[i,i]=1
    C0=zeros(r,d);C1=zeros(r,d)
    C0[0,0]=2;C1[0,0]=6
    C0[1:5,1:5]=Matrix([[1,1,0,0],[0,1,1,0],[0,0,1,1],[1,0,0,1]])
    C1[1:5,1:5]=Matrix([[2,0,1,0],[0,1,0,1],[1,0,1,0],[0,1,0,1]])
    c=Matrix([[1,0,0,0,0]]);b=Matrix([1,0,0,0,0])
    H0=C0*B;H1=C1*B
    assert H0*H1!=H1*H0 and H0**4!=zeros(r)
    cur=ReceiverReturn([A0,A1],B,[C0,C1],c,b,2,4)
    assert len(cur.plus.generators)==1 and len(cur.minus.generators)==1
    assert len(cur.suffix.generators)==1 and cur.suffix_count()==16
    assert cur.reachable_profile()['size']==16
    # The full operator can remain nonzero after four marks, but all receiver
    # outputs vanish because each return carries at least one factor of 2.
    for k in range(1,9):
        for j in range(2):
            letters=[(j,())]*k
            assert cur.eval(letters)==cur.ambient_eval(letters)
            if k>=4:assert cur.eval(letters)==0
    assert H0**4!=zeros(r)
    # Independent previous FI.02 oracle is explicitly expensive and used only
    # here. The production ReceiverReturn constructor never invokes it.
    from port_return_compiler import compile_returns
    full=compile_returns([A0,A1],B,[C0,C1],2)
    fullP=len(full['P']['basis'].basis)
    fullHs=[len(z.basis) for z in full['H']]
    assert fullP==17 and fullHs==[13,13]
    return {'physical_dimension':d,'full_port_dimension':r,'receiver_suffix_rank':len(cur.suffix.generators),
            'source_first_FI02_P_generators':fullP,'source_first_FI02_return_generators':fullHs,
            'reusable_code_states':cur.suffix_count(),'first_four_error_count_invisible':4,
            'lower_return_block_survives_four_errors':True,
            'whole_port_algebra_is_noncommutative':True}


def retarget_and_rational():
    A=[Matrix([[1,Rational(1,3)],[0,1]]),Matrix([[1,0],[1,1]])]
    B=Matrix([[1,0],[0,1]])
    C=[Matrix([[2,0],[0,1]])]
    c=Matrix([[1,1]]);b=Matrix([1,1])
    q=ReceiverReturn(A,B,C,c,b,2,3)
    c2=ReceiverReturn(A,B,[Matrix([[4,0],[0,2]])],c,b,2,3,strengths=[-1])
    assert q.suffix_count()==c2.suffix_count()
    assert all(q.eval([(0,(0,1))]*i)==q.ambient_eval([(0,(0,1))]*i) for i in range(6))
    invalid=0
    for args in [dict(p=4,precision=2),dict(p=2,precision=0)]:
        try:ReceiverReturn(A,B,C,c,b,**args)
        except ValueError:invalid+=1
    try:ReceiverReturn(A,B,[Matrix([[Rational(1,2),0],[0,1]])],c,b,2,3)
    except ValueError:invalid+=1
    assert invalid==3
    return {'p_unit_denominator':3,'legal_negative_strength':-1,'invalid_cases_rejected':invalid}



def uniform_precision():
    """One exact p-local acquisition must work at every subsequent precision."""
    rng=Random(198451)
    records=[];cases=0;compared=0
    for p in [2,3,5]:
      for d,r in [(2,1),(2,2),(3,2)]:
        for trial in range(3):
            A=[Matrix(d,d,lambda i,j:rng.randrange(-2,3)) for _ in range(2)]
            B=Matrix(d,r,lambda i,j:rng.randrange(-2,3))
            C=[Matrix(r,d,lambda i,j:rng.randrange(-2,3)) for _ in range(2)]
            c=Matrix(1,r,lambda i,j:rng.randrange(-2,3))
            b=Matrix(r,1,lambda i,j:rng.randrange(-2,3))
            uniform=UniformReceiver(A,B,C,c,b,p)
            assert uniform.checked and uniform.plus.verify_independent() and uniform.minus.verify_independent()
            for e in [1,2,3,4]:
                direct=ReceiverReturn(A,B,C,c,b,p,e)
                profile=uniform.at_precision(e)
                assert profile['full_port_state_profiles']==direct.suffix_count(),(p,e,d,r,'port')
                assert profile['additive_reachable_profiles']==direct.reachable_profile()['size'],(p,e,d,r,'reachable')
                compared+=1
            cases+=1
            if len(records)<6:
                records.append({'prime':p,'d':d,'r':r,'source_plus_generators':len(uniform.plus.basis),
                      'source_minus_generators':len(uniform.minus.basis),
                      'full_port_profiles_by_precision':[uniform.at_precision(e)['full_port_state_profiles'] for e in [1,2,3,4]]})
    # A first short word produces a rank-3 module whose third coordinate
    # initially has strength 4, but a later word lifts it to strength 2.
    E=lambda i,j,val: Matrix(3,3,lambda a,b: val if (a,b)==(i,j) else 0)
    A=[E(1,0,2),E(2,0,4),E(2,1,1)]
    B=Matrix([1,0,0]);C=[Matrix([[1,1,1]])];c=Matrix([[1]]);b=Matrix([1])
    lifting=UniformReceiver(A,B,C,c,b,2)
    assert lifting.plus.replacements>=1
    for e in [1,2,3,4,5]:
        compact=ReceiverReturn(A,B,C,c,b,2,e)
        assert lifting.at_precision(e)['full_port_state_profiles']==compact.suffix_count()
        assert lifting.at_precision(e)['additive_reachable_profiles']==compact.reachable_profile()['size']
    return {'independent_prime_local_charts':cases,'separate_precision_equivalence_checks':compared+5,
            'tested_primes':[2,3,5],'precision_levels':[1,2,3,4],
            'actual_word_valutation_replacement':lifting.plus.replacements,
            'examples':records}

def run():
    result={'small_independent_oracle':random_cases(),
            'p_adic_precision':valuation_and_breaker(),
            'hidden_noncommutative':hidden_noncommuting_case(),
            'retarget_and_rational':retarget_and_rational(),
            'uniform_precision':uniform_precision()}
    return result


if __name__=='__main__':
    evidence=run()
    (ROOT/'evidence').mkdir(exist_ok=True)
    (ROOT/'evidence'/'receiver_return_compiler.json').write_text(json.dumps(evidence,indent=2,sort_keys=True),encoding='utf-8')
    print(json.dumps(evidence,indent=2,sort_keys=True))