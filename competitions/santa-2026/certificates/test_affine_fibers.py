from itertools import product
from random import Random
from affine_fibers import Fiber, integer_roots, entry_classes, concrete_recipes, search
from coordinate_optimizer import value, closure, prune, schedule, replay
from support_bdd import acquire


def canonical(recipes):
    return {v:{(op,min(a,b),max(a,b)) if op in '+*' else (op,a,b) for op,a,b in rs} for v,rs in recipes.items()}


def literal(values,starts,limit):
    result={v:set() for v in set(values)-set(starts)}
    for a,b,op in product(set(values),set(values),'+-*/'):
        v=value(op,a,b,limit)
        if v in result and v not in (a,b):result[v].add((op,a,b))
    return canonical(result)


def main():
    assert integer_roots(1,-5,6)==(2,3)
    assert integer_roots(0,0,0) is None
    assert integer_roots(1,0,-2)==()
    rng=Random(1205);checked=0
    for _ in range(180):
        limit=rng.randrange(5,40);forms=[(rng.randrange(1,limit+1),0)]
        forms += [(rng.randrange(1,limit+1),rng.randrange(-4,5)) for _ in range(rng.randrange(2,8))]
        f=Fiber(forms,limit);starts=[forms[0][0]]
        targets=[forms[0][0]]
        if len(forms)>1:
            targets += [a for a,b in forms[1:] if b==0][:1]
        reachable,_=f.reachable_classes(starts,targets)
        fixed,entry,_=entry_classes(forms,starts,targets,limit)
        fixed_live,_=closure(starts,fixed,set(fixed),{})
        restricted=Fiber(forms,limit,parameters=entry)
        rr,_=restricted.reachable_classes(starts,targets)
        for s in entry:
            r=restricted.recipes(s,starts);live,_=closure(starts,r,set(r),{})
            assert canonical(r)==literal(restricted.dictionary(s),starts,limit)
            assert (s in rr)==(set(targets)<=live)
        for s in f.representatives():
            r=f.recipes(s,starts);live,_=closure(starts,r,set(r),{})
            assert canonical(r)==canonical(concrete_recipes(f.dictionary(s),starts,limit))
            assert not (set(targets)<=live and not set(targets)<=fixed_live) or s in entry
            assert (s in reachable)==(set(targets)<=live)
        for s in range(f.lo,f.hi+1):
            assert canonical(f.recipes(s,starts))==literal(f.dictionary(s),starts,limit)
            checked+=1
    # The interval may be enormous, but the two moving coordinates have only
    # finitely many recipe events. The specific shared witness is not supplied.
    starts=[6,19,2,93];targets=[300,319,600]
    forms=[(v,0) for v in starts]+[(100,2),(200,-2)]+[(v,0) for v in targets]
    f=Fiber(forms,10**18);best=None;witness=None
    reached,rounds=f.reachable_classes(starts,targets)
    fixed,entry,_=entry_classes(forms,starts,targets,f.limit)
    assert 7 in entry
    for s in reached:
        r=f.recipes(s,starts);support,*_=acquire(starts,targets,r)
        if support is None:continue
        live,g=closure(starts,r,support,{})
        assert set(targets)<=live
        p=schedule(prune(g,targets),starts,targets,f.limit,48,list(g))
        if p is not None and (best is None or len(p)<best):best=len(p);witness=(s,p)
    assert best==5,(best,witness)
    replay(starts,targets,f.limit,48,witness[1])
    # At s=7, both new ports are products of starting values, neither a collision.
    assert 7 in f.events
    assert len(set(f.dictionary(7)))==len(forms)
    assert ('*',6,19) in f.recipes(7,starts)[114]
    assert ('*',2,93) in f.recipes(7,starts)[186]
    old={1:('/',2,2),99:('+',93,6),100:('+',99,1),186:('*',2,93),
         7:('+',6,1),14:('*',2,7),200:('+',186,14),300:('+',100,200),
         319:('+',300,19),600:('*',300,2)}
    before=schedule(old,starts,targets,1000,48,list(old))
    after,info=search(starts,targets,1000,48,old,chart_cap=12)
    assert len(before)==10 and len(after)==5 and info['charts_discovered']==12
    replay(starts,targets,1000,48,after)
    large=Fiber([(10**17,1),(2,0),(7,0),(9,0),(10**17,-1)],10**18)
    assert large.hi-large.lo+1>10**17 and len(large.representatives())<100
    print('automatic deformation',len(before),'->',len(after),'literal grammar checks',checked,'constructed minimum',best,'witness',witness,'first-entry parameters',len(entry),'reachable fixture classes',len(reached),'fixed-point rounds',rounds,'large interval',large.hi-large.lo+1,'representatives',len(large.representatives()))

def retained_row():
    import json
    from pathlib import Path
    from coordinate_optimizer import ancestors, partners
    row=json.loads(Path(__file__).with_name('dictionary_width.json').read_text())
    D=row['dictionary_in_first_write_order'];starts=D[:4]
    targets=list(dict.fromkeys(row['missing_target_after_deleting_each_value']))
    limit=row['value_limit'];graph={};live=set(starts)
    assert len(D)==243 and len(targets)==30
    for v in D[4:]:
        masks,_=ancestors(starts,graph)
        rr=[r for a in sorted(live) for b,r in partners(v,a,limit) if b in live]
        graph[v]=min(rr,key=lambda r:((masks[r[1]]|masks[r[2]]).bit_count(),r));live.add(v)
    best,stats=search(starts,targets,limit,48,prune(graph,targets),chart_cap=8,
                      representative_cap=200,node_cap=100000)
    print(json.dumps(dict(scope='reconstructed numerical dictionary, not original register program',
                          shorter_program=None if best is None else len(best),**stats),sort_keys=True))


if __name__=='__main__':
    import sys
    main()
    if '--retained-row' in sys.argv:retained_row()
