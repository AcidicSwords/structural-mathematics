"""Independent finite semantic checks for the new cost-sensitive extension."""
from pathlib import Path
from itertools import combinations, product
import importlib.util,json,sys

from modulator import solve_modulator,verify_result,solve_decomposed,verify_decomposed


def partitions(n):
    if n == 0:
        yield ()
        return
    def rec(labels):
        if len(labels) == n:
            yield tuple(tuple(i+1 for i,label in enumerate(labels) if label==j)
                        for j in range(max(labels)+1))
        else:
            for label in range(max(labels)+2):
                yield from rec(labels+[label])
    yield from rec([0])


def brute(f,n):
    for bits in product((False,True),repeat=n):
        if all(any(bits[abs(v)-1] == (v>0) for v in clause) for clause in f):
            return {i+1:b for i,b in enumerate(bits)}
    return None


def gadget(a,b,c,d,e):
    return (b or c) and (d or e) and not(a and b) and not(b and d) and not(c and e)


def main():
    families=positive=negative=branches=0
    for n in range(5):
        pairs=tuple(combinations(range(1,n+1),2))
        for blocks in partitions(n):
            for mask in range(1<<len(pairs)):
                edges=tuple(pair for i,pair in enumerate(pairs) if mask&(1<<i))
                f=blocks+tuple((-a,-b) for a,b in edges)
                result=solve_modulator(f)
                expected=brute(f,n)
                assert (result.status=='sat')==(expected is not None)
                assert verify_result(f,result)
                decomposed=solve_decomposed(f)
                assert decomposed.status==result.status
                assert verify_decomposed(f,decomposed)
                families+=1
                positive+=result.status=='sat'
                negative+=result.status=='unsat'
                branches+=result.operations['branches_visited']
    # Empty demand and empty formula are different.
    assert solve_modulator(((),)).status=='unsat'
    assert solve_modulator(()).status=='sat'
    # Omitted proof branch must be rejected, rather than accepted as UNSAT.
    unsat=((1,),(2,),(3,),(-1,-2),(-2,-3))
    result=solve_modulator(unsat)
    assert result.status=='unsat' and len(result.certificate['branches'])==8
    result.certificate['branches'].pop()
    assert not verify_result(unsat,result)
    # Limiting work returns unsupported, not an unsound negative answer.
    assert solve_modulator(unsat,max_modulator=0).status=='unsupported'
    # Full incidence decomposition adds local conditioning cost instead of multiplying it.
    independent=tuple(clause for j in range(8) for clause in
                      ((3*j+1,3*j+2,3*j+3),(-3*j-1,-3*j-2),(-3*j-2,-3*j-3)))
    decomposed=solve_decomposed(independent)
    assert decomposed.status=='sat' and verify_decomposed(independent,decomposed)
    assert decomposed.operations['component_count']==8
    assert decomposed.operations['modulator_size']==24
    assert decomposed.operations['largest_modulator']==3
    assert decomposed.operations['branch_bound']==64
    # An exclusion-graph decomposition alone would be unsound: the positive block couples them.
    coupled=((1,3),(-1,-2),(-3,-4))
    assert solve_decomposed(coupled).operations['component_count']==1
    # All 32 local assignments determine exact fibers.
    counts={a:sum(gadget(a,*w) for w in product((False,True),repeat=4)) for a in (False,True)}
    assert counts=={False:2,True:1}
    twins={s:sum(counts[a]*counts[b] for a,b in product((False,True),repeat=2) if (a or b)==s) for s in (False,True)}
    assert twins=={False:4,True:5}
    # Complementary k-sets isolate each source row, in every tested size.
    continuation=[]
    for k in range(1,7):
        universe=set(range(2*k))
        rows=[set(s) for s in combinations(range(2*k),k)]
        for s in rows:
            t=universe-s
            assert sum(not bool(r&t) for r in rows)==1
        continuation.append({'k':k,'required_actual_rows':len(rows)})
    receipt={'status':'PASS','exhaustive_graph_partition_sources':families,
             'sat_sources':positive,'unsat_sources':negative,'branches_checked':branches,
             'padding_fibers':{'false':counts[False],'true':counts[True]},
             'duplicated_padded_fibers':{'false':twins[False],'true':twins[True]},
             'independent_factor_composition':decomposed.operations,
             'continuation_family':continuation,
             'scope':'Python finite checks; theorem proofs are separate Lean modules. Modulator branching bound is 2^k, not a universal polynomial bound.'}
    p=Path(__file__).with_name('theory_checks.json')
    p.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))


if __name__=='__main__':
    main()
