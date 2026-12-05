"""Exhaustive one-value exchange and actual write-budget regression."""
from random import Random
from itertools import product
from test_causal_families import literal_closure,replay
from neutral_exchange import exchanges


def check():
    rng=Random(9182);n=accepted=0
    for _ in range(220):
        L=rng.randint(4,12);B=set(rng.sample(range(1,L+1),rng.randint(1,3)))
        V=B|set(rng.sample(range(1,L+1),rng.randint(1,L)))
        T=set(rng.sample(sorted(V),rng.randint(1,min(4,len(V)))))-B
        if not T<=literal_closure(B,V,L):continue
        want=set()
        for h in V-B-T:
            W=V-{h}
            if T<=literal_closure(B,W,L):want.add((h,None));continue
            for v in set(range(1,L+1))-V:
                if T<=literal_closure(B,W|{v},L):want.add((h,v))
        report={};got={}
        for h,v,g,_ in exchanges(B,T,sorted(V),L,seconds=5,report=report):
            assert h not in g and len(g)<=len(V-B)
            replay(B,T,set(g),L,g);got[h,v]=g
        assert report['complete'] and set(got)==want,(B,T,V,L,got,want,report)
        n+=1;accepted+=len(got)
    print('PASS',n,'exhaustive exchange instances;',accepted,'actual one-for-one or zero-new witnesses',flush=True)


def scored_0470():
    # The source is already tracked as a receipt; retain all 30 targets
    # identified by the 30 distinct deletion-failure targets and source count.
    from pathlib import Path
    import json
    p=Path(__file__).with_name('dictionary_width.json')
    if not p.is_file():
        from row0470 import B,T,D,L
    else:
        r=json.loads(p.read_text());D=r['dictionary_in_first_write_order'];B=D[:4]
        T=set(r['missing_target_after_deleting_each_value']);L=r['value_limit']
        assert r['source_program_length']==240
    assert len(D)==243 and len(T)==30
    report={};n=0
    for h,v,g,_ in exchanges(B,T,D,L,seconds=60,report=report):
        assert v is not None and len(g)==239
        replay(B,T,set(g),L,g);n+=1
    assert report['complete'] and n==90,(n,report)
    print('PASS scored_0470: 90 cost-neutral dictionaries, not physical savings',report,flush=True)

if __name__=='__main__':check();scored_0470()
