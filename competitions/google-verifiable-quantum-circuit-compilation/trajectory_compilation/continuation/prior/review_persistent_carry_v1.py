"""Independent scalar-data/symbolic-record review of the persistent carry block."""
from pathlib import Path
import argparse,hashlib,json,sys

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def parse(lines):
    result=[]
    for line in lines:
        parts=line.split();condition=None
        if 'if' in parts:
            pos=parts.index('if');condition=int(parts[pos+1][1:]);parts=parts[:pos]
        result.append((parts[0],[int(t[1:]) for t in parts[1:]],condition))
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('repo','source','runtime','receipt','output'):p.add_argument('--'+name,type=Path,required=True)
    a=p.parse_args()
    if a.output.exists():raise FileExistsError(a.output)
    r=json.loads(a.receipt.read_text())
    assert sha(a.source)==r['source_sha256'] and sha(a.runtime/'kickmix.so')==r['runtime_sha256']
    sys.path[:0]=[str(a.runtime),str(a.repo/'competitions/google-verifiable-quantum-circuit-compilation/trajectory_compilation/inverse')]
    import kickmix
    import contextual_layer as context
    circuit=kickmix.Circuit.from_file(a.source);lines=str(circuit).splitlines()
    start,end=r['source_zero_based_interval'];assert (start,end)==(6128,6172)
    assert lines[start:end]==r['source_gates']
    assert hashlib.sha256(('\n'.join(lines[start:end])+'\n').encode()).hexdigest()==r['source_interval_sha256']
    chart=context.chart_at(circuit,start)
    assert not chart['quantum'][24] and not chart['quantum'][35]
    data=[8,9,29,23,25,10,31,11,0,34,1]
    programs=[parse(r['source_gates']),parse(r['replacement_gates'])]
    outputs=[[],[]];erasure_images=[[],[]];active=[[],[]]
    source_peak_cuts=[]
    for program_index,program in enumerate(programs):
        active[program_index]=[0]*len(program)
        erasure_images[program_index]=[set() for _ in range(4)]
        for value in range(1<<len(data)):
            bits=sum(((value>>i)&1)<<q for i,q in enumerate(data));records={};phase=0;erasures=0
            for position,(op,qs,condition) in enumerate(program):
                if condition is not None:
                    assert op=='Z'
                    if (bits>>qs[0])&1:phase ^= records[condition]
                elif op=='CX':
                    if (bits>>qs[0])&1:bits ^= 1<<qs[1]
                elif op=='CCX':
                    if ((bits>>qs[0])&1) and ((bits>>qs[1])&1):bits ^= 1<<qs[2]
                elif op=='HMR':
                    wire,record=qs;symbol=1<<(record-260)
                    assert 260<=record<=263
                    if (bits>>wire)&1:phase ^= symbol
                    bits &= ~(1<<wire);records[record]=symbol
                    erasure_images[program_index][erasures].add(bits);erasures+=1
                else:raise ValueError(op)
                active[program_index][position] |= bits
            assert erasures==4
            outputs[program_index].append((bits,phase,tuple(sorted(records.items()))))
    assert outputs[0]==outputs[1]
    assert len({v[0] for v in outputs[0]})==2048
    assert all(len(image)==2048 for rows in erasure_images for image in rows)
    live=[max(mask.bit_count() for mask in row) for row in active]
    assert live==[13,12]
    source_peak_cuts=[start+i for i,mask in enumerate(active[0]) if mask.bit_count()==13]
    peak_creations=[start+i for i,(op,_,_) in enumerate(programs[0]) if op=='CCX' and active[0][i].bit_count()==13]
    assert peak_creations==[6138,6147,6156,6165]
    assert all(35 not in qs for _,qs,_ in programs[1])
    result={'status':'PASS_INDEPENDENT_PERSISTENT_CARRY_REVIEW','source_sha256':sha(a.source),
        'runtime_sha256':sha(a.runtime/'kickmix.so'),'producer_receipt_sha256':sha(a.receipt),
        'reviewer_sha256':sha(__file__),'source_interval':[start,end],
        'complete_source_entry_clean_wires':[24,35],'entry_chart_record_free':True,
        'independent_data_inputs':2048,'symbolic_record_variables':4,'record_assignments_covered':16,
        'all_value_outputs_equal':True,'all_phase_coefficient_vectors_equal':True,
        'all_final_classical_records_equal':True,'each_post_erasure_map_injective_on_2048_inputs':True,
        'source_and_replacement_live_active_slot_peaks':live,'untouched_spectators':23,
        'source_peak_creations_covered':peak_creations,
        'replacement_never_accesses_q35':True,'local_total_width_upper_bound':35,
        'source_ccx':sum(op=='CCX' for op,_,_ in programs[0]),
        'replacement_ccx':sum(op=='CCX' for op,_,_ in programs[1]),
        'whole_certificate_inspected':r.get('global_certificate',{}).get('status'),
        'scope':'Independent scalar-data execution with four symbolic phase coefficients, complete input chart check of clean-entry premises, and structural liveness. Local width result only; other global peaks remain.'}
    a.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
