#!/usr/bin/env python3
"""Exact source-driven promise, projective, question and operator-group checks."""
import sys
import json
from pathlib import Path
from itertools import product,combinations
from math import comb
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"src"))
from discriminator_compiler import compile_source_wave
from promise_discriminator import (
  reachable,projective,zero_questions,optimal_questions,ask,
  monomial_grammar,compose,commuting_breaker,profile,units
)

def source():
    k=20;m=16;q=(1<<19)|1
    p=(1<<1,1<<5,1<<10,1<<15)
    h=(1<<1)|(1<<2);g=(1<<5)|(1<<4)
    v=(1<<10)|(1<<8);w=(1<<15)|(1<<13)
    return k,m,q,[
      [(1,0,0),(2,p[0],h),(4,p[1],g),(8,p[2],v)],
      [(1,0,w),(2,p[0],g),(4,p[3],w),(8,p[2]^p[1],h)]
    ]

def inversion_count(w):
    prior_B=0;inv=0
    for a in w:
        if a:prior_B+=1
        else:inv+=prior_B
    return inv

def run():
    k,m,q,raw=source()
    obs,canon,cert=compile_source_wave(k,m,q,raw)
    assert obs.r==3 and cert.state_count==128 and len(cert.witness_rows)==3
    basis=[tuple(int(i==y) for i in range(8)) for y in range(8)]
    initial=[tuple(sign*int(i==y) for i in range(8))
             for y in range(8) for sign in (1,-1)]
    attained=reachable(cert,initial)
    assert len(set(attained["initial"]))==16 and len(attained["states"])==64
    assert max(len(w) for _,w in attained["access"].values())==2
    # All future individual scalar zero flags are FALSE: each whole letter
    # preserves odd total amplitude mod2; receiver becomes the sum mod2.
    assert all(v%2 for v in cert.receiver)
    for A in cert.operators:
        assert all(sum(int(A[i,j]) for i in range(8))%2==1 for j in range(8))
    assert all(cert.output(z)%2==1 for z in attained["states"])
    gauge=projective(cert,attained)
    assert len(gauge["classes"])==8
    assert set(map(len,gauge["classes"].values()))=={8}
    menu=zero_questions(cert,gauge)
    assert len(menu)==16
    question=optimal_questions(menu,8)
    assert len(question["fixed_masks"])==4 and question["adaptive_depth"]==3
    for z in attained["states"]:
        i=gauge["mapping"][z]
        assert ask(question["tree"],profile(cert,z),m)==i
        for mask,coeff in menu.items():
            assert (sum(a*b for a,b in zip(coeff,profile(cert,z)))%m==0)==bool(mask>>i&1)
    # A three-fixed-test suite, if it distinguished 8 states, would have
    # three balanced 4/4 questions. There are just six balanced masks,
    # and all three-way combinations distinguish at most four outcomes.
    balanced=[t for t in menu if t.bit_count()==4]
    assert len(balanced)==6
    assert all(len({tuple(t>>i&1 for t in triple) for i in range(8)})<8
               for triple in combinations(balanced,3))
    G=monomial_grammar(cert,basis)
    assert G["success"] and len(G["group"])==16
    assert max(map(len,G["group"].values()))==5
    A,B=G["actions"];unit=G["identity"]
    assert A[0]==tuple(y^3 for y in range(8))
    assert B[0]==tuple(y^1 for y in range(8))
    assert A[1]==(3,3,11,11,7,7,15,15)
    assert B[1]==(7,15,7,15,3,11,3,11)
    zeta=(unit[0],(9,)*8)
    AB=compose(A,B,m);BA=compose(B,A,m)
    assert AB!=BA and AB[0]==BA[0]
    assert AB[1]==tuple(9*x%m for x in BA[1])
    assert compose(compose(A,A,m),compose(B,B,m),m)==zeta
    assert G["identity"]==reduce_word(G,(0,)*4)
    assert G["identity"]==reduce_word(G,(1,)*4)
    breaker=commuting_breaker(cert,(0,1),(1,0))
    assert breaker["difference"]==8
    assert breaker["distinguishing_future"]==[]
    # Exact word-normal-form consequence for ALL possible short orderings.
    for length in range(9):
        for word in product((0,1),repeat=length):
            canonical=(0,)*word.count(0)+(1,)*word.count(1)
            t=reduce_word(G,word)
            s=reduce_word(G,canonical)
            scalar=9 if inversion_count(word)%2 else 1
            assert t==(s[0],tuple(scalar*x%m for x in s[1]))
    # Independent full enumeration of small signed inversion counts.
    for a,b in ((2,2),(2,4),(4,4),(6,6)):
        parity=[0,0]
        for word in product((0,1),repeat=a+b):
            if word.count(0)==a:parity[inversion_count(word)%2]+=1
        assert parity[0]-parity[1]==comb((a+b)//2,a//2)
    total=comb(72,36);excess=comb(36,18)
    even=(total+excess)//2;odd=(total-excess)//2
    assert (even,odd)==(221256270142955957252,221256270133880821952)
    assert reduce_word(G,(0,)*36+(1,)*36)==G["identity"]
    assert reduce_word(G,(0,)*35+(1,0)+(1,)*35)==zeta
    info={"physical_coordinates":1<<k,"initial_codes":16,
          "numerical_full":cert.state_count,"numerical_reachable":len(attained["states"]),
          "individual_zero_states":1,"linear_zero_states":len(gauge["classes"]),
          "unit_orbit_sizes":[len(z) for z in gauge["classes"].values()],
          "nonadaptive_tests":question["fixed_tests"],"adaptive_depth":question["adaptive_depth"],
          "adaptive_tree":question["tree"],"test_signatures":len(menu),
          "source_operator_group_size":len(G["group"]),
          "twisted_commutator_unit":9,"source_breaker":breaker,
          "schedule_total":total,"schedule_value_1":even,"schedule_value_9":odd}
    return info

def reduce_word(G,word):
    x=G["identity"]
    for a in word:x=compose(x,G["actions"][a],16)
    return x

if __name__=="__main__":
    result=run()
    print(json.dumps(result,indent=2,sort_keys=True))
