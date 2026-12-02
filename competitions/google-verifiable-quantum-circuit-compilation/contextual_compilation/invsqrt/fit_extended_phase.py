"""Exact CEGIS for quadratic phase representations in all live qubit probes.

Discovery starts with actual input rows; every proposed fit is then checked on
the complete certified domain. Inconsistency returns a small XOR certificate.
"""
from __future__ import annotations
import argparse
import hashlib
from itertools import combinations
import json
from pathlib import Path
import random
import time

def solve(columns,phase,n_inputs,seed=20261202,max_rounds=40):
    n=len(columns);features=[()]+[(i,) for i in range(n)]+list(combinations(range(n),2))
    raw=[v.to_bytes((n_inputs+7)//8,'little') for v in columns]
    phase_raw=phase.to_bytes((n_inputs+7)//8,'little');basis={};rows=[]
    def getbit(raw,index):return (raw[index//8]>>(index%8))&1
    def add(index):
        pattern=sum(getbit(raw[j],index)<<j for j in range(n))
        value=0
        for j,f in enumerate(features):
            if all(pattern>>k&1 for k in f):value|=1<<j
        rhs=getbit(phase_raw,index);rows.append({'input_index':index,'x':index+1,'qubit_pattern':pattern,'phase_bit':rhs})
        witness=1<<(len(rows)-1)
        while value:
            pivot=value.bit_length()-1
            if pivot not in basis:
                basis[pivot]=(value,rhs,witness);return None
            v,r,w=basis[pivot];value^=v;rhs^=r;witness^=w
        if rhs:
            selected=[rows[j] for j in range(len(rows)) if witness>>j&1]
            # Independently recheck the contradiction using original rows.
            sum_features=0;sum_rhs=0
            for row in selected:
                pattern=row['qubit_pattern'];v=0
                for j,f in enumerate(features):
                    if all(pattern>>k&1 for k in f):v|=1<<j
                sum_features^=v;sum_rhs^=row['phase_bit']
            assert sum_features==0 and sum_rhs==1
            return selected
        return None
    rng=random.Random(seed);pending=sorted(set([0,n_inputs-1]+[rng.randrange(n_inputs) for _ in range(64)]))
    checked=0
    for iteration in range(max_rounds):
        for index in pending:
            contradiction=add(index)
            if contradiction is not None:return {'status':'PROVED_NO_QUADRATIC_REPRESENTATIVE','feature_count':len(features),'row_rank':len(basis),'rows_seen':len(rows),'contradiction_rows':contradiction,'iterations':iteration+1}
        solution=0
        for pivot,(value,rhs,_) in sorted(basis.items()):
            if ((value&solution).bit_count()&1)^rhs:solution|=1<<pivot
        output=0;selected=[]
        for j,feature in enumerate(features):
            if not solution>>j&1:continue
            value=(1<<n_inputs)-1
            for i in feature:value&=columns[i]
            output^=value;selected.append(feature)
        error=output^phase;checked+=1
        if not error:return {'status':'PASS_EXACT_QUADRATIC_REPRESENTATIVE','feature_count':len(features),'row_rank':len(basis),'rows_seen':len(rows),'selected_features':selected,'domain_inputs':n_inputs,'full_domain_checks':checked,'iterations':iteration+1}
        pending=[]
        for _ in range(64):
            if not error:break
            low=error&-error;pending.append(low.bit_length()-1);error^=low
    return {'status':'UNKNOWN_ROUND_LIMIT','row_rank':len(basis),'rows_seen':len(rows),'full_domain_checks':checked}

def main():
    p=argparse.ArgumentParser();p.add_argument('metadata',type=Path);p.add_argument('--output',type=Path,required=True);args=p.parse_args()
    meta=json.loads(args.metadata.read_text());root=args.metadata.parent
    assert meta['status']=='EXACT_REACHED_PREFIX_STATE' and meta['minimum_x']==1
    n_inputs=meta['input_count'];assert n_inputs==meta['maximum_x']
    wires=list(range(meta['qubit_count']));columns=[]
    for q in wires:
        name=f'q{q:02d}.bin';data=(root/name).read_bytes()
        assert hashlib.sha256(data).hexdigest()==meta['files_sha256'][name]
        # Exporter stores x at bit x. CEGIS uses zero-based input index x-1.
        columns.append((int.from_bytes(data,'little')>>1)&((1<<n_inputs)-1))
    cut=root.parent/'macro_domains'/f'macro_{meta["start_index"]+1:05d}.json'
    domain=json.loads(cut.read_text());assert domain['status']=='PASS_PREFIX_BOUNDARY'
    assert domain['source_circuit_sha256']==meta['source_circuit_sha256']
    local=domain['local_qubits'];terms=domain['certificate']['phase_ANF'];phase=0
    for term in terms:
        v=(1<<n_inputs)-1
        for j,q in enumerate(local):
            if term>>j&1:v&=columns[wires.index(q)]
        phase^=v
    started=time.perf_counter();report=solve(columns,phase,n_inputs)
    report.update({'metadata_sha256':hashlib.sha256(args.metadata.read_bytes()).hexdigest(),'cut_sha256':hashlib.sha256(cut.read_bytes()).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'seconds':time.perf_counter()-started,'scope':'Exact quadratic representability on the independently certified reachable cut, using every listed live qubit as a probe; not an unrestricted circuit lower bound.'})
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='contradiction_rows'},indent=2))

if __name__=='__main__':main()
