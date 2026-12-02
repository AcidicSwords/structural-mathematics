"""Source-bound cubic carry extension, complete proof, and exact degree breakers.

Run with Python 3.13 and the pinned native runtime. This adds a research
candidate; it deliberately does not replace the retained submission.
"""
from __future__ import annotations
import argparse
from itertools import combinations
import hashlib
import json
from pathlib import Path
import random
import subprocess
import sys
import time

SOURCE_SHA = '19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1'
RUNTIME_SHA = 'c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def find_repo():
    for parent in Path(__file__).resolve().parents:
        if (parent/'AGENTS.md').exists() and (parent/'competitions').is_dir():
            return parent
    return None


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path,default=find_repo())
    parser.add_argument('--source',type=Path,required=True)
    parser.add_argument('--runtime',type=Path,required=True)
    parser.add_argument('--metadata',type=Path)
    parser.add_argument('--work',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    if args.repo is None:
        parser.error('Pass --repo or place this script under the research repository.')
    if sha(args.source)!=SOURCE_SHA or sha(args.runtime/'kickmix.so')!=RUNTIME_SHA:
        raise ValueError('Source or native runtime differs from the retained source.')
    args.work.mkdir(parents=True,exist_ok=True)
    if any(args.work.iterdir()):
        raise FileExistsError('Use an empty work directory for this replay.')
    if args.output.exists():
        raise FileExistsError('Refusing to replace a retained receipt.')
    started=time.monotonic()
    comp=args.repo/'competitions/google-verifiable-quantum-circuit-compilation'
    inverse=comp/'trajectory_compilation/inverse'
    sys.path[:0]=[str(inverse),str(args.runtime.resolve())]
    if args.metadata:
        sys.path.insert(0,str(args.metadata.resolve()))
    import numpy as np
    import kickmix
    import contextual_layer as context
    import history_layer as history
    import contract_and_layers as local
    import certify_invsqrt
    from exact_record_gate_cost import count
    from trajectory_span import MAXIMUM, Span

    circuit=kickmix.Circuit.from_file(args.source)
    lines=str(circuit).splitlines()
    bindings={str(path.relative_to(args.repo)):sha(path) for path in
              [inverse/'contextual_layer.py',inverse/'history_layer.py',
               inverse/'contract_and_layers.py',inverse/'trajectory_span.py',
               comp/'trajectory_compilation/frames/lifetime_pack.cc']}

    def chart_data(cut):
        window=history.window_at(lines,cut,circuit.num_qubits)
        if window is None:
            raise ValueError('Expected source rolling-carry layer is absent.')
        chart=context.chart_at(circuit,cut)
        wires=window['remaining_wires'];n=len(wires)
        rows=[window['map'][window['target'] if q==window['erased'] else q] for q in wires]
        matrix=[r&((1<<n)-1) for r in rows]
        direction=sum(((r>>(n+1))&1)<<i for i,r in enumerate(rows))
        inv=local.inverse(matrix)
        if inv is None:
            raise ValueError('The specified affine completion is not invertible.')
        w=sum(((r&direction).bit_count()&1)<<i for i,r in enumerate(inv))
        pivot=(w&-w).bit_length()-1;indices=[i for i in range(n) if i!=pivot]
        columns=[chart['quantum'][q] for q in wires]
        quotient=[columns[i]^(columns[pivot] if w>>i&1 else 0) for i in indices]
        ca,cb=[wires.index(q) for q in window['controls']]
        return window,chart,wires,matrix,w,indices,columns,quotient,columns[ca]&columns[cb]

    # A finite dual vector is a checkable rejection certificate: XOR of
    # every degree <=d observation is zero, while XOR of the target is one.
    def degree_breaker(cut,degree,data):
        window,chart,wires,matrix,w,indices,columns,quotient,wanted=data
        values=sorted(set(range(1,1025))|{MAXIMUM}|
                      set(random.Random(202612024).sample(range(1,MAXIMUM+1),16384)))
        sample=[context.pack_samples(q,values) for q in quotient]
        monomials=[()]+[term for d in range(1,degree+1)
                       for term in combinations(range(len(sample)),d)]
        full=(1<<len(values))-1
        span=Span()
        for term in monomials:
            value=full
            for i in term:value &= sample[i]
            span.add(value,term)
        target=context.pack_samples(wanted,values)
        remainder,_=span.reduce(target)
        if not remainder:
            raise ValueError('The advertised degree rejection did not replay.')
        dual=1<<(remainder.bit_length()-1)
        for pivot,(row,_) in sorted(span.rows.items()):
            if (row&dual).bit_count()&1:dual ^= 1<<pivot
        assert (target&dual).bit_count()&1
        for term in monomials:
            value=full
            for i in term:value &= sample[i]
            assert not ((value&dual).bit_count()&1)
        witness=[values[i] for i in range(len(values)) if dual>>i&1]
        return {'cut':cut,'direction':hex(w),'degree_at_most':degree,
                'status':'EXACT_FINITE_DUAL_OBSTRUCTION','sample_count':len(values),
                'observation_columns':len(monomials),'observation_rank':len(span.rows),
                'target_augmented_rank':len(span.rows)+1,'witness_inputs':witness,
                'witness_size':len(witness),'all_monomial_parities':0,'target_parity':1,
                'scope':'No polynomial of this degree in this fixed quotient can represent the update on the full legal domain. No global circuit lower bound.'}

    data=chart_data(6138)
    window,chart,wires,matrix,w,indices,columns,quotient,wanted=data
    assert w==0x1800000
    q=chart['quantum'];a,b,c,s=q[8],q[9],q[29],q[25]
    r=q[24]^q[23]
    g=s&(r^a^b^c^((a^c)&(b^c)))
    assert g==wanted
    states=np.zeros(MAXIMUM,dtype=np.uint64)
    for i,column in enumerate(columns):
        bits=np.unpackbits(np.frombuffer(column.to_bytes((MAXIMUM+8)//8,'little'),dtype=np.uint8),bitorder='little')[1:MAXIMUM+1]
        states |= bits.astype(np.uint64)<<i
    pivot=(w&-w).bit_length()-1
    keys=states^(((states>>pivot)&1)*np.uint64(w))
    distinct_states=int(np.unique(states).size);distinct_keys=int(np.unique(keys).size)
    assert distinct_states==distinct_keys==MAXIMUM
    breakers=[degree_breaker(6138,2,data)]
    for cut in (6147,6156,6165):
        breakers.append(degree_breaker(cut,3,chart_data(cut)))

    # The quotient frame makes q24=r. Dirty q24 is modified and restored;
    # no clean wire is used by the cubic transvection.
    assert window['end']==6144 and window['target']==35 and window['erased']==24
    assert window['erased_value']==1<<24
    n=len(wires);rows=[window['map'][window['target'] if x==window['erased'] else x] for x in wires]
    constant=sum(((row>>n)&1)<<i for i,row in enumerate(rows))
    saved_record=circuit.num_bits
    gates=[f'Z q24 if b{saved_record}','CX q23 q24']
    frame=['CX q8 q24','CX q9 q24','CX q29 q24','CX q29 q8','CX q29 q9']
    gates+=frame+['CCX q8 q9 q24','CCX q25 q24 q23','CCX q8 q9 q24']+frame[::-1]
    gates+=['CX q23 q24']+local.affine_gates(matrix,constant,wires)
    gates+=['SWAP q35 q24',f'BIT_STORE0 b{window["record"]}',f'BIT_INVERT b{window["record"]} if b{saved_record}']

    # Compose only exact, disjoint, byte-bound earlier replacements.
    base=inverse/'receipts'
    universal=json.loads((base/'universal_contractions.json').read_text())
    contextual=json.loads((base/'contextual_341.json').read_text())
    for name,receipt in [('universal_contractions.json',universal),('contextual_341.json',contextual)]:
        assert receipt['source_sha256']==SOURCE_SHA and receipt['status'].startswith('PASS_')
        bindings[str((base/name).relative_to(args.repo))]=sha(base/name)
    block={'start':6138,'end':6144,'gates':gates,
           'original_block_sha256':hashlib.sha256('\n'.join(lines[6138:6145]).encode()).hexdigest()}
    blocks=universal['blocks']+[{'start':contextual['start'],'end':contextual['end'],
        'original_block_sha256':contextual['original_block_sha256'],
        'gates':contextual['replacement_gates']},block]
    output=[];position=0
    for item in sorted(blocks,key=lambda b:b['start']):
        assert item['start']>=position
        assert item['original_block_sha256']==hashlib.sha256('\n'.join(lines[item['start']:item['end']+1]).encode()).hexdigest()
        output+=lines[position:item['start']]+item['gates'];position=item['end']+1
    output+=lines[position:]
    prefix=next(i for i,line in enumerate(output) if not line.startswith(('REGISTER ','APPEND_TO_REGISTER ')))
    output[prefix:prefix]=[f'HMR q22 b{saved_record}']
    unpacked=args.work/'composed.kmx';unpacked.write_text('\n'.join(output)+'\n')
    compiler=comp/'trajectory_compilation/frames/lifetime_pack.cc'
    packer=args.work/'lifetime_pack'
    subprocess.run(['g++','-O3','-std=c++20',str(compiler),'-o',str(packer)],check=True)
    packed=args.work/'invsqrt.kmx'
    run=subprocess.run([str(packer),str(unpacked),str(packed),'--affine'],check=True,text=True,stdout=subprocess.PIPE)
    statistics=json.loads(run.stdout)
    candidate=kickmix.Circuit.from_file(packed)
    candidate_path=args.work/'invsqrt.kmb';candidate.to_file(candidate_path,format='kmb')
    certificate=certify_invsqrt.certify(candidate_path)
    cost=count(candidate_path)
    assert cost['expected']['Toffoli_like']['numerator']==5741
    assert cost['expected']['Toffoli_like']['denominator']==4
    assert cost['expected']['arbitrary_Z_rotations']['decimal']==33
    assert candidate.num_qubits==36 and len(statistics['peak_entries'])==284
    for relative,digest in bindings.items():
        if sha(args.repo/relative)!=digest:raise ValueError('A bound source changed during replay.')
    report={'status':'PASS_EXACT_CUBIC_EXTENSION_AND_GLOBAL_COMPOSITION',
        'source_sha256':SOURCE_SHA,'runtime_sha256':RUNTIME_SHA,'script_sha256':sha(__file__),
        'source_bindings':bindings,'candidate_sha256':sha(candidate_path),
        'formula':'g=s*(r+a+b+c+(a+c)*(b+c)); r=q24 XOR q23, a=q8, b=q9, c=q29, s=q25',
        'full_domain_inputs':MAXIMUM,'distinct_input_states':distinct_states,
        'distinct_quotient_values':distinct_keys,'exact_quotient_degree':3,
        'degree_breakers':breakers,'replacement':block,
        'prefix_gates':[f'HMR q22 b{saved_record}'],'preserved_record':window['record'],
        'fresh_record':saved_record,'new_clean_ancillas':0,'local_toffolis_before':1,
        'local_toffolis_after':3,'replacement_regions':len(blocks),
        'packing_statistics':statistics,'global_certificate':certificate,
        'exact_expected_cost':cost,'priced_improvement':False,
        'seconds':time.monotonic()-started,
        'scope':'Exact finite-domain extension with complete all-input/all-record ideal verification. Global width stays 36; extra expected Toffolis=2. No organizer or leaderboard improvement.'}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'candidate_sha256':report['candidate_sha256'],
        'exact_quotient_degree':3,'peak_entries':len(statistics['peak_entries']),
        'qubits':candidate.num_qubits,'toffoli_like':cost['expected']['Toffoli_like'],
        'witness_sizes':[r['witness_size'] for r in breakers],'seconds':report['seconds']},indent=2),flush=True)


if __name__=='__main__':
    main()
