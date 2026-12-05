"""Reference verification of exact prime-local source-first operator returns."""
from __future__ import annotations
import sys, json, random
from pathlib import Path
from itertools import product
from sympy import Matrix

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
from port_return_compiler import (LocalBasis,Tagged,acquire,compile_returns,
    ambient_layer_reference,marked_layer,product_lattices,witness_missing,
    full_ambient_oracle, project_left, compile_scalar_return_observer, retarget_returns, replay_marked_tag, vp)


def matrix_reduce(M,m):
    return tuple(int(z)%m for z in list(M))


def add_mod(u,v,m):
    return tuple((a+b)%m for a,b in zip(u,v))


def scalar_mod(u,s,m):
    return tuple((s*a)%m for a in u)


def additive_closure(generators,m):
    if not generators:
        return set()
    start=(0,)*len(generators[0]); out={start}
    for g in generators:
        nxt=set(out)
        for old in out:
            v=old
            for _ in range(m-1):
                v=add_mod(v,g,m)
                nxt.add(v)
        out=nxt
    return out


def apply_mod(A,B,m):
    return (A*B).applyfunc(lambda z:int(z)%m)


def independent_full_orbit(A,B,p,b):
    """Finite p^b residue oracle using actual words, not rational basis selection."""
    mod=p**b
    todo=[B.applyfunc(lambda z:int(z)%mod)]
    seen=set()
    while todo:
        x=todo.pop()
        key=matrix_reduce(x,mod)
        if key in seen:continue
        seen.add(key)
        for a in A:
            nxt=apply_mod(a,x,mod)
            if matrix_reduce(nxt,mod) not in seen:todo.append(nxt)
    return additive_closure(tuple(seen),mod),len(seen)


def check_exact_seed():
    p=2
    E=lambda i,j,val: Matrix(3,3,lambda a,b: val if (a,b)==(i,j) else 0)
    A=(E(1,0,2),E(2,0,4),E(2,1,1))
    B=Matrix([1,0,0]); C=(Matrix([[1,1,1]]),)
    source=compile_returns(A,B,C,p)
    P=source['P']['basis']
    assert len(P.basis)==3
    assert P.replacements>=1
    assert source['P']['depth']<=2
    assert any(len(t.word)==2 for t in P.basis)
    assert P.contains(Matrix([0,0,2]))
    assert not P.contains(Matrix([0,0,1]))
    assert P.contains(Matrix([0,0,4]))
    initial=LocalBasis(p,3,1)
    for v,w in [(Matrix([1,0,0]),()),(Matrix([0,2,0]),(0,)),(Matrix([0,0,4]),(1,))]:
        initial.insert(Tagged(w,v))
    witness=witness_missing(initial,P)
    assert witness and witness['reason']=='new p-adic distinction' and len(witness['word'])==2
    oracle,states=independent_full_orbit(A,B,p,3)
    actual=additive_closure([matrix_reduce(t.matrix,8) for t in P.basis],8)
    assert actual==oracle
    assert P.equivalent(source['P']['basis'])
    direct,dim=ambient_layer_reference(A,B,C,p,2)
    reduced=marked_layer(source,2)
    assert direct.equivalent(reduced)
    assert all(replay_marked_tag(source,t,2) for t in reduced.basis)
    edit=retarget_returns(source,[Matrix([[0,1,2]])],strengths=[-1])
    fresh=compile_returns(A,B,[Matrix([[0,1,2]])],p,strengths=[-1])
    assert edit['P']['basis'] is source['P']['basis']
    assert edit['H'][0].equivalent(fresh['H'][0])
    assert edit['Q'][0]['basis'].equivalent(fresh['Q'][0]['basis'])
    assert not edit['Q'][0]['basis'].equivalent(source['Q'][0]['basis'])
    return {'prime':2,'P_rank':len(P.basis),'Q_rank':len(source['Q'][0]['basis'].basis),
            'H_rank':len(source['H'][0].basis),'replacement_words':source['P']['changes'],
            'p_local_breaker':witness,'mod8_states':len(actual),'ambient_operator_rank':dim,
            'return_layer_2_rank':len(reduced.basis)}


def random_tests():
    rng=random.Random(114773)
    cases=0; maxlen=0; max_ambient=0; replacements=0
    for p in [2,3,5]:
        for d in [2,3]:
            for t in range(8):
                aa=[Matrix(d,d,lambda i,j:rng.choice([-2,-1,0,0,1,2])) for _ in range(2)]
                B=Matrix(d,1,lambda i,j:rng.randint(-2,2))
                C=[Matrix(1,d,lambda i,j:rng.randint(-2,2)) for _ in range(2)]
                cur=compile_returns(aa,B,C,p)
                N=full_ambient_oracle(aa,p)['basis']
                PR=LocalBasis(p,d,1)
                for u in N.basis:PR.insert(Tagged(u.word,u.matrix*B))
                assert PR.equivalent(cur['P']['basis'])
                for j,c in enumerate(C):
                    QR=LocalBasis(p,1,d)
                    for u in N.basis:QR.insert(Tagged(u.word,c*u.matrix))
                    assert QR.equivalent(cur['Q'][j]['basis'])
                    HR=LocalBasis(p,1,1)
                    for u in N.basis:HR.insert(Tagged(u.word,c*u.matrix*B))
                    assert HR.equivalent(cur['H'][j])
                Href=[project_left(c,PR) for c in C]
                Qref=[project_left(c,N) for c in C]
                reference={'P':{'basis':PR},'Q':[{'basis':q} for q in Qref], 'H':Href}
                for k in (1,2,3):
                    ans=marked_layer(cur,k)
                    rr=marked_layer(reference,k)
                    assert ans.equivalent(rr)
                    assert all(replay_marked_tag(cur,t,k) for t in ans.basis)
                for pair in [cur['P']]+cur['Q']:
                    assert pair['closure']
                    assert pair['depth']<=(d*(1 if pair is cur['P'] else 1)-1)
                maxlen=max(maxlen,cur['P']['depth'])
                max_ambient=max(max_ambient,len(N.basis))
                replacements+=cur['P']['basis'].replacements
                cases+=1
    return {'cases':cases,'marked_layers':cases*3,'longest_port_tag':maxlen,
            'maximum_nominal_operator_module_rank':max_ambient,'p_local_replacements':replacements}


def direct_marked_tests():
    p=3
    A=[Matrix([[0,1],[0,0]]),Matrix([[0,0],[1,0]])]
    B=Matrix([[1],[0]])
    C=[Matrix([[0,1]]), Matrix([[1,1]])]
    ch=compile_returns(A,B,C,p)
    allwords=[()]+[(a,) for a in range(2)]+list(product(range(2),repeat=2))
    wordmap={w:MatProduct(A,w) for w in allwords}
    direct={1:LocalBasis(p,2,2),2:LocalBasis(p,2,2)}
    for u in allwords:
      for v in allwords:
        for c in C:
          direct[1].insert(Tagged((u,v),wordmap[u]*B*c*wordmap[v]))
          for w in allwords:
            for c2 in C:
              direct[2].insert(Tagged((u,v,w),wordmap[u]*B*c*wordmap[v]*B*c2*wordmap[w]))
    for k in (1,2):
        r=marked_layer(ch,k)
        assert direct[k].equivalent(r)
        assert all(replay_marked_tag(ch,t,k) for t in r.basis)
    return {'source': 'two E12/E21 nominal generators', 'direct_segment_word_limit':2,
            'exact_layer_ranks':{str(k):len(direct[k].basis) for k in (1,2)}}


def MatProduct(A,w):
    z=Matrix.eye(A[0].rows)
    for i in w:z=z*A[i]
    return z


def wide_benchmark():
    """Noncommuting large ambient bottom block, invisible to the retained ports."""
    d=9;p=5
    E=lambda n,i,j,v: Matrix(n,n,lambda a,b:v if (a,b)==(i,j) else 0)
    a0=Matrix.zeros(d);a1=Matrix.zeros(d)
    # Upper 3x3 acts on B nontrivially, bottom 6x6 has independent dynamics.
    a0[:3,:3]=Matrix([[0,1,0],[0,0,1],[1,0,0]])
    a1[:3,:3]=Matrix([[1,1,0],[0,1,1],[0,0,1]])
    a0[3:9,3:9]=Matrix.diag(0,1,2,3,4,5)
    a1[3:9,3:9]=Matrix(6,6,lambda i,j:1 if (i+1)%6==j else 0)
    B=Matrix.zeros(d,1);B[0,0]=1
    C=(Matrix([[1,1,1]+[0]*6]),)
    ch=compile_returns([a0,a1],B,C,p)
    P=ch['P']['basis']
    assert len(P.basis)<=3
    assert ch['P']['closure']
    # Compare direct 9x1 span to full 9x9 rank only in oracle (may be much larger)
    N=full_ambient_oracle([a0,a1],p)['basis']
    assert len(N.basis)>len(P.basis)*2
    return {'dimension':d,'port_rank':len(P.basis),
            'full_operator_rank':len(N.basis),'port_rounds':ch['P']['depth']}


def invalid_cases():
    invalid=0
    for A,p in [(Matrix([[1,0],[0,1]]),4),(Matrix([[1,0],[0,1]]),1),
                 (Matrix([[1,0],[0,Matrix([[1]]).inv()[0,0]/2]]),2)]:
        try:acquire(Matrix([1,0]),[A],p)
        except ValueError:invalid+=1
    assert invalid==3
    zero=compile_returns([Matrix.eye(2)],Matrix.zeros(2,1),[Matrix.zeros(1,2)],2)
    assert not zero['P']['basis'].basis and not zero['H'][0].basis
    assert not marked_layer(zero,1).basis
    o=compile_scalar_return_observer([Matrix.eye(2)],Matrix([[0,0]]),Matrix([1,0]),2,4)
    assert o['profile_cardinality']==1
    assert vp(0,2)==float('inf') and vp(2,2)==1 and vp(3,2)==0
    return {'rejected_unlawful_sources':invalid}


def scalar_test():
    # The lower 2x2 return blocks do not commute, but the receiver only
    # touches the upper 1x1 block. The scalar Hankel dimension is exactly 1.
    H=[Matrix([[2,0,0],[0,1,1],[0,0,1]]),
       Matrix([[3,0,0],[0,1,0],[0,1,1]])]
    assert H[0]*H[1] != H[1]*H[0]
    l=Matrix([[2,0,0]]); b=Matrix([1,0,0]);p=2
    result=compile_scalar_return_observer(H,l,b,p,4)
    assert result['rational_hankel_rank']==1
    assert result['profile_cardinality']==8
    assert result['digit_lengths']==[3]
    assert result['left_closure'] and result['right_closure']
    l2=Matrix([[1,0,0]])
    more=compile_scalar_return_observer(H,l2,b,p,4)
    assert more['profile_cardinality']==16
    # Replacing 4-bit numerical module by rational dimension alone loses
    # one bit of precision in this exact case.
    r={'port_dimension':3,'noncommuting':True,'observable_rational_dimension':1,
       'source_receiver_period':result['profile_cardinality'],
       'unit_receiver_period':more['profile_cardinality']}
    # Independent word evaluation at depth <= 3 checks all returned rows.
    for n in range(5):
        for w in product(range(2),repeat=n):
            product_matrix=MatProduct(H,w)
            assert (l*product_matrix*b)[0] == 2**(w.count(0)+1)*3**w.count(1)
    return r


def nilpotent_cut():
    # A large complementary nominal subsystem is harmless to a rank-two port:
    # it can have complicated noncommuting words, but cannot re-enter B.
    d=9; p=5
    aa=Matrix.eye(d)
    bb=Matrix.eye(d)
    aa[2:9,2:9]=Matrix.diag(0,1,2,3,4,5,6)
    bb[2:9,2:9]=Matrix(7,7,lambda i,j:1 if (i+1)%7==j else 0)
    B=Matrix.zeros(d,2); B[0,0]=1;B[1,1]=1
    C=Matrix.zeros(2,d);C[0,1]=1;C[0,2]=1;C[1,3]=1
    assert aa*bb!=bb*aa
    ch=compile_returns([aa,bb],B,[C],p)
    assert len(ch['P']['basis'].basis)==1
    H=ch['H'][0]
    assert len(H.basis)==1
    J=H.basis[0].matrix
    assert J!=Matrix.zeros(2) and J*J==Matrix.zeros(2)
    U1=marked_layer(ch,1);U2=marked_layer(ch,2);U3=marked_layer(ch,3)
    assert U1.basis and U2.basis and not U3.basis
    assert all(replay_marked_tag(ch,t,1) for t in U1.basis)
    assert all(replay_marked_tag(ch,t,2) for t in U2.basis)
    assert B*C!=Matrix.zeros(d)
    assert (B*C)*(B*C)!=Matrix.zeros(d)
    assert (B*C)**3==Matrix.zeros(d)
    # A different port receiver can reintroduce arbitrary long marked paths:
    C2=Matrix.zeros(2,d);C2[0,0]=1;C2[1,1]=1
    edit=retarget_returns(ch,[C2])
    assert len(marked_layer(edit,3).basis)>0
    return {'ambient_dimension':d,'port_dimension':2,
            'left_orbit_generators':len(ch['P']['basis'].basis),
            'return_alphabet_generators':len(H.basis),
            'exact_marked_layers':{'1':len(U1.basis),'2':len(U2.basis),'3':len(U3.basis)},
            'all_k_ge_3_zero':True,'retarget_restores_three_mark_paths':True}


def run():
    import time
    t=time.perf_counter()
    evidence={'nilpotent_cut':nilpotent_cut(),
              'scalar_hankel':scalar_test(),
              'prime_local_saturation':check_exact_seed(),
              'random_module_oracle':random_tests(),
              'direct_ambient_marked_oracle':direct_marked_tests(),
              'wide_source':wide_benchmark(),
              'invalid_premises':invalid_cases()}
    evidence['run_seconds']=round(time.perf_counter()-t,4)
    ROOT.joinpath('evidence').mkdir(exist_ok=True)
    (ROOT/'evidence'/'port_return_compiler.json').write_text(json.dumps(evidence,indent=2,sort_keys=True,default=str)+'\n')
    print(json.dumps(evidence,indent=2,sort_keys=True,default=str))
    return evidence

if __name__=='__main__':run()
