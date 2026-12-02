"""Retain one carry frame across four native inverse-square-root transitions.

A universal eleven-input/four-record truth table checks the complete native
44-instruction arithmetic interval. The optional whole-circuit verifier keeps
all later measurement-record consumers unchanged. This is a width-local
construction with four extra CCX, not a cheaper complete submission.
"""
from __future__ import annotations
import argparse,hashlib,json,sys,time
from pathlib import Path

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def maj(a,b,c):return [f'CX q{a} q{b}',f'CX q{a} q{c}',f'CCX q{b} q{c} q{a}']
def uma(a,b,c):return [f'CCX q{b} q{c} q{a}',f'CX q{a} q{c}',f'CX q{c} q{b}']
def top(a,b,c,out):
    # MAJ, copy carry, UMA; the two CCXs conjugated across the copy become one.
    return [f'CX q{a} q{b}',f'CX q{a} q{c}',f'CX q{a} q{out}',
            f'CCX q{b} q{c} q{out}',f'CX q{a} q{c}',f'CX q{c} q{b}']

def run(lines, q, records,domain):
    q=list(q);b={};phase=0;peak=0
    for line in lines:
        t=line.split();op=t[0]
        condition=domain
        if 'if' in t:
            index=t.index('if');condition=b[int(t[index+1][1:])];t=t[:index]
        args=[int(x[1:]) for x in t[1:]]
        if op=='X':q[args[0]]^=condition
        elif op=='CX':q[args[1]]^=q[args[0]]&condition
        elif op=='CCX':q[args[2]]^=q[args[0]]&q[args[1]]&condition
        elif op=='HMR':
            wire,bit=args
            assert condition==domain
            m=records[bit];phase^=q[wire]&m;q[wire]=0;b[bit]=m
        elif op=='Z':phase^=q[args[0]]&condition
        else:raise ValueError(line)
        peak=max(peak,sum(bool(v) for v in q))
    return q,b,phase,peak

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,required=True)
    p.add_argument('--source',type=Path,required=True)
    p.add_argument('--runtime',type=Path,required=True)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--whole-circuit',action='store_true')
    a=p.parse_args()
    if a.work.exists():raise FileExistsError('Refusing to overwrite research output directory')
    source_sha='19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1'
    runtime_sha='c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e'
    if sha(a.source)!=source_sha or sha(a.runtime/'kickmix.so')!=runtime_sha:raise ValueError('Source/runtime mismatch')
    sys.path[:0]=[str(a.runtime),
      str(a.repo/'competitions/google-verifiable-quantum-circuit-compilation/trajectory_compilation/inverse'),
      str(a.repo/'competitions/google-verifiable-quantum-circuit-compilation/contextual_compilation')]
    import kickmix
    c=kickmix.Circuit.from_file(a.source);lines=str(c).splitlines();start,end=6128,6172
    original=lines[start:end]
    assert original[0]=='CX q8 q9' and original[-1]=='HMR q35 b263'
    assert sum(x.startswith('CCX ') for x in original)==5
    body=[f'HMR q24 b{m}' for m in range(260,264)]+maj(8,9,29)
    stages=[(23,25,8),(10,31,23),(11,0,10)]
    for i,(x,y,z) in enumerate(stages):body += [f'Z q{z} if b{260+i}']+maj(x,y,z)
    body += ['Z q11 if b263']+top(34,1,11,24)
    for x,y,z in reversed(stages):body+=uma(x,y,z)
    body+=list(reversed(maj(8,9,29)))+['CX q8 q29','CX q9 q29']
    assert not any('q35' in x.split() for x in body)
    assert sum(x.startswith('CCX ') for x in body)==9
    # Eleven independent data inputs and all sixteen raw measurement records.
    data_wires=[8,9,29,23,25,10,31,11,0,34,1]
    count=1<<15;domain=(1<<count)-1
    def column(k):return sum(((x>>k)&1)<<x for x in range(count))
    q=[0]*36
    for k,w in enumerate(data_wires):q[w]=column(k)
    # All other34-11 physical data wires may independently be arbitrary:
    # neither block accesses them, and equality on the active interface
    # tensors with the identity on these spectator wires.
    records={260+k:column(11+k) for k in range(4)}
    old=run(original,q,records,domain);new=run(body,q,records,domain)
    assert old[:3]==new[:3], 'Value/record/phase mismatch on full independent local domain'
    a.work.mkdir(parents=True)
    text='\n'.join(lines[:start]+body+lines[end:])+'\n'
    out=kickmix.Circuit(text)
    kmx=a.work/'persistent_carry.kmx';kmb=a.work/'persistent_carry.kmb'
    out.to_file(kmx);out.to_file(kmb,format='kmb')
    report={'status':'PASS_UNIVERSAL_FOUR_STAGE_PERSISTENT_CARRY',
      'source_sha256':source_sha,'runtime_sha256':runtime_sha,'producer_sha256':sha(__file__),
      'source_zero_based_interval':[start,end],
      'source_interval_sha256':hashlib.sha256(('\n'.join(original)+'\n').encode()).hexdigest(),
      'source_gates':original,'replacement_gates':body,
      'local_contract':{'independent_data_bits':11,'all_record_assignments':16,'combined_assignments_checked':count,
        'entry_zero_wires':[24,35],'exit_zero_wire':35,'final_carry_wire':24,'live_phase_records':[260,261,262,263],
        'value_map_equal':True,'classical_records_equal':True,'branch_sign_equal':True,
        'erasure_functional':'Every measured original carry is reconstructible from the retained eleven input bits; replacement measures a known zero and restores its exact carry phase.'},
      'resources':{'source_ccx':5,'replacement_ccx':9,'extra_ccx':4,
        'source_nonzero_active_slots_peak':old[3],'replacement_nonzero_active_slots_peak':new[3],
        'unchanged_spectator_slots':23,'source_whole_width_upper_bound_in_window':old[3]+23,
        'replacement_whole_width_upper_bound_in_window':new[3]+23,
        'complete_circuit_declared_qubits':out.num_qubits,'complete_circuit_declared_bits':out.num_bits},
      'candidate_kmb_sha256':sha(kmb),'candidate_kmx_sha256':sha(kmx),
      'scope':'One source-bound multi-step width contraction on all independent data inputs and measurement records, with four extra CCX. Other whole-circuit width peaks remain; no score improvement asserted.'}
    if a.whole_circuit:
        import certify_invsqrt
        report['global_certificate']=certify_invsqrt.certify(kmb)
    (a.work/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    assert sha(a.source)==source_sha and sha(a.runtime/'kickmix.so')==runtime_sha
    print(json.dumps({k:v for k,v in report.items() if k not in ['source_gates','replacement_gates','global_certificate']},indent=2))
if __name__=='__main__':main()
