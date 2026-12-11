"""Check the reduced universal core's acquired parameter without enumerating branches."""
from pathlib import Path
import sys,json

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'compiler'))
from universal_solver import construct,reduce_constructed_target,solve_cnf,satisfies
from modulator import incidence_components,parse_blocks,acquire_modulator,verify_modulator


def family(m):
    assert m>=1
    y=m+1
    z=2*m+2
    clauses=[]
    for x in range(1,m+1):
        zi=m+1+x
        clauses.extend([(x,y),(x,y,zi),(-x,y)])
    clauses.append((-y,z))
    return tuple(clauses),{y:True,z:True}


def main():
    rows=[]
    for m in (1,2,4,8):
        f,w=family(m)
        assert satisfies(f,w)
        r=reduce_constructed_target(construct(f))
        components=incidence_components(r.formula)
        assert len(components)==1
        _,blocks,edges,atoms=parse_blocks(r.formula)
        deleted,packing,_=acquire_modulator(atoms,edges)
        assert verify_modulator(atoms,edges,deleted,packing)
        assert len(packing)==m+1
        assert len(deleted)==3*(m+1)
        assert len(atoms)==7*m+2
        assert sum(len(c)+1 for c in r.formula)==25*m+3
        outcome=solve_cnf(f,max_modulator=0)
        assert outcome.status=='unsupported'
        assert outcome.operations['largest_modulator']==3*(m+1)
        assert outcome.operations['branch_bound']==2**(3*(m+1))
        assert outcome.operations['branches_visited']==0
        rows.append({'m':m,'source_symbols':sum(len(c)+1 for c in f),
                     'reduced_atoms':len(atoms),'reduced_symbols':sum(len(c)+1 for c in r.formula),
                     'incidence_components':len(components),'disjoint_obstruction_count':len(packing),
                     'acquired_deletion_size':len(deleted),'branch_bound':outcome.operations['branch_bound'],
                     'branches_enumerated':0})
    receipt={'status':'PASS','cases':rows,'scope':'Checks a satisfiable connected reduced occurrence family with linear local deletion parameter. No runtime lower bound is asserted; no exponential branch enumeration was performed.'}
    Path(__file__).with_name('reduced_core_parameter_checks.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))


if __name__=='__main__':
    main()
