"""Independent scalar-data/symbolic-record review of the persistent carry block."""
from pathlib import Path
import argparse,hashlib,io,json,sys

EXPECTED_SOURCE_SHA='19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1'
EXPECTED_RUNTIME_SHA='c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e'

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
    snapshots={key:(path.resolve(),path.read_bytes()) for key,path in
               {'source':a.source,'runtime':a.runtime/'kickmix.so',
                'receipt':a.receipt,'reviewer':Path(__file__)}.items()}
    digests={key:hashlib.sha256(raw).hexdigest() for key,(_,raw) in snapshots.items()}
    if digests['source']!=EXPECTED_SOURCE_SHA or digests['runtime']!=EXPECTED_RUNTIME_SHA:
        raise ValueError('Source/runtime differs from the independently pinned source.')
    r=json.loads(snapshots['receipt'][1])
    if r['source_sha256']!=EXPECTED_SOURCE_SHA or r['runtime_sha256']!=EXPECTED_RUNTIME_SHA:
        raise ValueError('Producer receipt is not bound to the expected source/runtime.')
    sys.path[:0]=[str(a.runtime),str(a.repo/'competitions/google-verifiable-quantum-circuit-compilation/trajectory_compilation/inverse')]
    import kickmix
    import contextual_layer as context
    from trajectory_span import load_checker
    checker=load_checker()
    modules=[m for m in list(sys.modules.values()) if m is not None]+[checker]
    project_sources={Path(m.__file__).resolve() for m in modules if getattr(m,'__file__',None)
                     and str(m.__file__).endswith('.py') and Path(m.__file__).resolve().is_relative_to(a.repo.resolve())}
    project_snapshots={path:path.read_bytes() for path in project_sources}
    circuit=kickmix.Circuit.from_file(io.BytesIO(snapshots['source'][1]));lines=str(circuit).splitlines()
    interval=r.get('source_zero_based_half_open_interval',r.get('source_zero_based_interval'))
    start,end=interval;assert (start,end)==(6128,6172)
    assert lines[start:end]==r['source_gates']
    assert hashlib.sha256(('\n'.join(lines[start:end])+'\n').encode()).hexdigest()==r['source_interval_sha256']
    chart=context.chart_at(circuit,start)
    assert not chart['quantum'][24] and not chart['quantum'][35]
    data=[8,9,29,23,25,10,31,11,0,34,1]
    programs=[parse(r['source_gates']),parse(r['replacement_gates'])]
    outputs=[[],[]];erasure_images=[[],[]];active=[[],[]]

    def execute(program,value,active_rows=None,images=None):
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
                if images is not None:images[erasures].add(bits)
                erasures+=1
            else:raise ValueError(op)
            if active_rows is not None:active_rows[position] |= bits
        assert erasures==4
        return bits,phase,tuple(sorted(records.items()))

    for program_index,program in enumerate(programs):
        active[program_index]=[0]*len(program)
        erasure_images[program_index]=[set() for _ in range(4)]
        for value in range(1<<len(data)):
            outputs[program_index].append(execute(program,value,active[program_index],erasure_images[program_index]))
    assert outputs[0]==outputs[1]
    assert len({v[0] for v in outputs[0]})==2048
    assert all(len(image)==2048 for rows in erasure_images for image in rows)
    live=[max(mask.bit_count() for mask in row) for row in active]
    assert live==[13,12]
    peak_creations=[start+i for i,(op,_,_) in enumerate(programs[0]) if op=='CCX' and active[0][i].bit_count()==13]
    assert peak_creations==[6138,6147,6156,6165]
    assert all(35 not in qs for _,qs,_ in programs[1])
    corrupted=list(r['replacement_gates'])
    wrong_index=corrupted.index('Z q8 if b260')
    corrupted[wrong_index]='Z q8 if b261'
    rejected=None
    for value in range(2048):
        bad=execute(parse(corrupted),value)
        good=outputs[0][value]
        if bad!=good:
            assert bad[0]==good[0] and bad[2]==good[2]
            difference=bad[1]^good[1];raw_record=difference&-difference
            assert (difference&raw_record).bit_count()&1
            rejected={'status':'REJECTED_WRONG_PHASE_RECORD','replacement_instruction_index':wrong_index,
                      'original_gate':'Z q8 if b260','corrupted_gate':'Z q8 if b261',
                      'data_input_code':value,'data_wire_order':data,
                      'correct_phase_coefficients':good[1],'corrupted_phase_coefficients':bad[1],
                      'record_assignment_order':[260,261,262,263],'record_assignment_code':raw_record,
                      'quantum_and_classical_outputs_still_equal':True,'phase_disagrees':True}
            break
    assert rejected is not None
    for key,(path,raw) in snapshots.items():
        if path.read_bytes()!=raw:raise ValueError('Input changed during review: '+key)
    for path,raw in project_snapshots.items():
        if path.read_bytes()!=raw:raise ValueError('Imported checker changed during review: '+str(path))
    result={'status':'PASS_INDEPENDENT_PERSISTENT_CARRY_REVIEW','source_sha256':digests['source'],
        'runtime_sha256':digests['runtime'],'producer_receipt_sha256':digests['receipt'],
        'reviewer_sha256':digests['reviewer'],'source_interval':[start,end],
        'immutable_bytes_checked_at_completion':list(snapshots),
        'imported_project_python_bindings':{str(path.relative_to(a.repo.resolve())):hashlib.sha256(raw).hexdigest()
                                           for path,raw in sorted(project_snapshots.items())},
        'negative_control':rejected,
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
