"""Fit cheap exact phase representatives on independently certified real cuts."""
from __future__ import annotations
import argparse
import hashlib
from itertools import combinations
import json
from pathlib import Path
import numpy as np

ROOT=Path(__file__).resolve().parent
SOURCE=ROOT/'reference_sources/nasir26/public_frontier_invsqrt.kmx'

def column(patterns,term):
    return int.from_bytes(np.packbits((patterns&term)==term,bitorder='little').tobytes(),'little')

def fit(patterns,anf,n,max_cubic=2):
    values=np.asarray(patterns,dtype=np.uint64)
    features=[0]+[1<<i for i in range(n)]+[(1<<i)|(1<<j) for i,j in combinations(range(n),2)]
    basis={}
    def reduce(value):
        expression=0
        for pivot in sorted(basis,reverse=True):
            if value>>pivot&1:
                vector,expr=basis[pivot];value^=vector;expression^=expr
        return value,expression
    for index,feature in enumerate(features):
        value,expression=reduce(column(values,feature));expression^=1<<index
        if value:basis[value.bit_length()-1]=(value,expression)
    target=0
    for term in anf:target^=column(values,term)
    residual,expression=reduce(target);cubic=[]
    if residual:
        if not max_cubic:return None,{'quadratic_feasible':False,'quadratic_feature_rank':len(basis)}
        seen={}
        for triple in combinations(range(n),3):
            term=sum(1<<i for i in triple);r,e=reduce(column(values,term))
            if r==residual:
                expression^=e;cubic=[term];break
            if max_cubic>=2 and (r^residual) in seen:
                other,other_e=seen[r^residual];expression^=e^other_e;cubic=[other,term];break
            if r and r not in seen:seen[r]=(term,e)
        if not cubic:return None,{'quadratic_feasible':False,'quadratic_feature_rank':len(basis),'cubic_search_limit':max_cubic}
    terms=[term for i,term in enumerate(features) if expression>>i&1]+cubic
    actual=0
    for term in terms:actual^=column(values,term)
    assert actual==target,'solver residual check failed'
    return terms,{'quadratic_feasible':not cubic,'quadratic_feature_rank':len(basis),'cubic_terms':len(cubic),'total_terms':len(terms)}

def main():
    p=argparse.ArgumentParser();p.add_argument('--domains',type=Path,default=ROOT.parent/'math_bridge/macro_domains');p.add_argument('--output',type=Path,default=ROOT/'evidence/phase_feature_fits.json');args=p.parse_args()
    lines=SOURCE.read_text().splitlines();rows=[];replacements=[]
    for path in sorted(args.domains.glob('macro_*.json')):
        domain=json.loads(path.read_text())
        if domain.get('status')!='PASS_PREFIX_BOUNDARY':continue
        cert=domain['certificate'];qs=domain['local_qubits'];start=domain['start_index'];end=domain['end_index']
        assert cert['block_sha256']==hashlib.sha256('\n'.join(lines[start:end+1]).encode()).hexdigest()
        before=sum(l.split()[0] in {'CCX','CSWAP','CCZ'} for l in lines[start+1:end])
        terms,meta=fit(domain['allowed_input_patterns'],cert['phase_ANF'],len(qs),min(2,max(0,before-1)))
        row={'domain_file':str(path.relative_to(ROOT.parent)),'domain_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'start_index':start,'end_index':end,'input_patterns':len(domain['allowed_input_patterns']),'local_qubits':qs,'original_static_toffoli_like_inside_guard':before,**meta}
        if terms is not None:
            gates=[]
            for term in terms:
                wires=[q for i,q in enumerate(qs) if term>>i&1]
                gates.append(('NEG' if not wires else {1:'Z',2:'CZ',3:'CCZ'}[len(wires)])+''.join(f' q{q}' for q in wires))
            new_cost=sum(term.bit_count()==3 for term in terms)
            row.update({'status':'EXACT_CHEAPER_PHASE_REPRESENTATIVE' if new_cost<before else 'NO_COST_GAIN','replacement_phase_ANF':terms,'replacement_gates':gates,'replacement_static_toffoli_like_inside_guard':new_cost})
            if new_cost<before:replacements.append((start,end,[lines[start]]+gates+[lines[end]]))
        else:row['status']='NO_CHEAPER_REPRESENTATIVE_FOUND'
        rows.append(row)
    patched_digest=None
    if replacements:
        patched=lines.copy()
        for start,end,replacement in reversed(replacements):patched[start:end+1]=replacement
        output=ROOT/'outputs/public_frontier_contextual_phase.kmx'
        output.write_text('\n'.join(patched)+'\n')
        patched_digest=hashlib.sha256(output.read_bytes()).hexdigest()
    report={'status':'EXACT_LOCAL_REWRITES_PENDING_WHOLE_CIRCUIT_CHECK' if replacements else 'EXACT_PHASE_SEARCH_NO_GAIN','fitter_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_text_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),'patched_text_sha256':patched_digest,'patched_blocks':len(replacements),'static_toffoli_like_removed':sum(r['original_static_toffoli_like_inside_guard']-r.get('replacement_static_toffoli_like_inside_guard',r['original_static_toffoli_like_inside_guard']) for r in rows if r['status']=='EXACT_CHEAPER_PHASE_REPRESENTATIVE'),'fits':rows,'limits':'Uses only exact all-input prefix domains from independent checker; no sampled reachable set admitted. Local replacements preserve quantum data and sign phase and discard only proven-dead classical outputs. Complete circuit acceptance and actual score remain separate. Sparse cubic search covers coordinate monomials, not arbitrary affine-parity CCZ gates.'}
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'cuts':len(rows),'patched_blocks':len(replacements),'static_toffoli_like_removed':report['static_toffoli_like_removed'],'fits':[{k:r[k] for k in ['start_index','input_patterns','original_static_toffoli_like_inside_guard','status']} for r in rows]},indent=2))

if __name__=='__main__':main()
