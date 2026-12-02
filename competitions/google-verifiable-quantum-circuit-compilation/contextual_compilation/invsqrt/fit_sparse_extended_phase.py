"""Exact bounded coordinate-CCZ search in an actual, certified 44-wire cut."""
from __future__ import annotations
import argparse
import hashlib
from itertools import combinations
import json
from pathlib import Path
import random
import time
from fit_macro_phases import fit

def main():
    parser=argparse.ArgumentParser();parser.add_argument('metadata',type=Path);parser.add_argument('--output',type=Path,required=True);args=parser.parse_args()
    meta=json.loads(args.metadata.read_text());root=args.metadata.parent
    assert meta['status']=='EXACT_REACHED_PREFIX_STATE' and meta['minimum_x']==1
    n_inputs=meta['input_count'];n=meta['qubit_count'];columns=[];raw=[]
    for q in range(n):
        name=f'q{q:02d}.bin';data=(root/name).read_bytes()
        assert hashlib.sha256(data).hexdigest()==meta['files_sha256'][name]
        raw.append(data);columns.append(int.from_bytes(data,'little'))
    cut=root.parent/'macro_domains'/f'macro_{meta["start_index"]+1:05d}.json'
    domain=json.loads(cut.read_text());assert domain['status']=='PASS_PREFIX_BOUNDARY'
    assert domain['source_circuit_sha256']==meta['source_circuit_sha256']
    global_anf=[sum(1<<q for i,q in enumerate(domain['local_qubits']) if term>>i&1) for term in domain['certificate']['phase_ANF']]
    def pattern(x):return sum(((raw[q][x//8]>>(x%8))&1)<<q for q in range(n))
    rng=random.Random(20261202);xs=sorted(set([1,n_inputs]+[rng.randrange(1,n_inputs+1) for _ in range(2048)]))
    patterns=[pattern(x) for x in xs]
    # A finite actual-input subset suffices to prove a negative claim. A
    # positive fit is accepted only after the entire input domain is checked.
    started=time.perf_counter();terms,detail=fit(patterns,global_anf,n,2)
    status='PROVED_NO_QUADRATIC_OR_TWO_COORDINATE_CCZ_ON_ACTUAL_SUBSET' if terms is None else 'CANDIDATE_SUBSET_FIT'
    counterexample=None
    if terms is not None:
        target=0;actual=0;mask=((1<<(n_inputs+1))-1)^1
        for term in global_anf:
            v=mask
            for q in range(n):
                if term>>q&1:v&=columns[q]
            target^=v
        for term in terms:
            v=mask
            for q in range(n):
                if term>>q&1:v&=columns[q]
            actual^=v
        error=target^actual
        if error:
            counterexample=(error&-error).bit_length()-1;status='SUBSET_FIT_REJECTED_BY_FULL_DOMAIN'
        else:status='PASS_FULL_DOMAIN_SPARSE_PHASE_REPRESENTATIVE'
    report={'status':status,'metadata_sha256':hashlib.sha256(args.metadata.read_bytes()).hexdigest(),'cut_sha256':hashlib.sha256(cut.read_bytes()).hexdigest(),'fitter_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'linear_algebra_helper_sha256':hashlib.sha256((Path(__file__).parent/'fit_macro_phases.py').read_bytes()).hexdigest(),'source_circuit_sha256':meta['source_circuit_sha256'],'start_index':meta['start_index'],'qubits':n,'whole_domain_inputs':n_inputs,'discriminator_rows':[{'x':x,'qubit_pattern':p,'phase_bit':sum((p&t)==t for t in global_anf)%2} for x,p in zip(xs,patterns)],'target_global_ANF':global_anf,'selected_terms':terms,'detail':detail,'counterexample_x':counterexample,'seconds':time.perf_counter()-started,'limits':'Exact enumeration of all coordinate cubic monomials modulo the full quadratic feature span on these actual rows, searching zero, one or two such monomials. Does not rule out CCZ gates on synthesized affine parities, new workspace, other cuts, or different algorithms. Positive results require an independent whole-circuit check.'}
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in {'discriminator_rows','target_global_ANF'}},indent=2))

if __name__=='__main__':main()
