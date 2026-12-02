"""Exact guard-weighted cost of independent repairs at the retained width peaks."""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

SOURCE_SHA='19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1'
RUNTIME_SHA='c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e'
COMPOSED_SHA='9773b0f863df0d5e2a72c159b0cb38cce0e23d25fb50d4a742c9726ee3c517c1'
RECEIPTS={'combined_current.json':'64453223fa77be20369aa9d34f83615ef446969644479fb06bf5b7ca324619fc',
 'universal_contractions.json':'6405ff0594bf55cf748b95da27ff4166998b60f381b299af525bd03a09c515e4',
 'contextual_341.json':'0b0a1f47efa45fe8dad341a8aa653dab3a81ec0f333945695b2c589fb4c9bb33'}


def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path,required=True)
    parser.add_argument('--source',type=Path,required=True)
    parser.add_argument('--runtime',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    if args.output.exists():raise FileExistsError(args.output)
    if sha(args.source)!=SOURCE_SHA or sha(args.runtime/'kickmix.so')!=RUNTIME_SHA:
        raise ValueError('Source or native runtime differs from the retained source.')
    comp=args.repo/'competitions/google-verifiable-quantum-circuit-compilation'
    base=comp/'trajectory_compilation/inverse/receipts'
    receipts={}
    for name,digest in RECEIPTS.items():
        if sha(base/name)!=digest:raise ValueError('Retained receipt changed: '+name)
        receipts[name]=json.loads((base/name).read_text())
    sys.path[:0]=[str(comp/'structure_transport/phase'),str(args.runtime.resolve())]
    import kickmix
    from phase_runtime import trace_program,load_checker
    from exact_record_gate_cost import probability
    circuit=kickmix.Circuit.from_file(args.source);lines=str(circuit).splitlines()
    contextual=receipts['contextual_341.json']
    blocks=receipts['universal_contractions.json']['blocks']+[
       {'start':contextual['start'],'end':contextual['end'],
        'original_block_sha256':contextual['original_block_sha256'],
        'gates':contextual['replacement_gates']}]
    output=[];position=0
    for block in sorted(blocks,key=lambda b:b['start']):
        assert block['start']>=position
        assert block['original_block_sha256']==hashlib.sha256('\n'.join(lines[block['start']:block['end']+1]).encode()).hexdigest()
        output+=lines[position:block['start']]+block['gates'];position=block['end']+1
    output+=lines[position:]
    text='\n'.join(output)+'\n'
    assert hashlib.sha256(text.encode()).hexdigest()==COMPOSED_SHA
    composed=kickmix.Circuit(text)
    assert str(composed).splitlines()==output
    peaks={p['line']-1:p['instruction'] for p in receipts['combined_current.json']['packing_statistics']['peak_entries']}
    for i,op in peaks.items():assert output[i]==op
    checker=load_checker();engine=checker.Engine(1);counts={}

    def tap(state):
        if state.start_index not in peaks:return
        tokens=state.line.split();guard=state.active
        if 'if' in tokens:
            guard=engine.cmul(guard,state.classical[int(tokens[-1][1:])])
        counts[state.start_index]=probability(guard)

    trace=trace_program(str(composed),qubit_count=composed.num_qubits,bit_count=composed.num_bits,
                        input_qubits=list(range(22)),input_values=[1],on_cut=tap)
    assert len(counts)==len(peaks)==285
    expected=sum(counts.values(),Fraction(0))
    assert expected==Fraction(547,2)
    histogram=dict(sorted(Counter(str(p) for p in counts.values()).items()))
    assert histogram=={'1':262,'1/2':21,'1/4':1,'3/4':1}
    baseline_path=comp/'observer_compilation/inverse/baseline_replay.json'
    baseline=json.loads(baseline_path.read_text())['raw_organizer_result']
    assert baseline['circuit_sha256']==SOURCE_SHA and baseline['num_qubits']==36
    allowance=Fraction(str(baseline['toffoli_equivalent']))/35
    modules=[m for m in list(sys.modules.values()) if m is not None]+[checker]
    sources={Path(m.__file__).resolve() for m in modules if getattr(m,'__file__',None)
             and str(m.__file__).endswith('.py') and Path(m.__file__).resolve().is_relative_to(args.repo.resolve())}
    bindings={str(p.relative_to(args.repo.resolve())):sha(p) for p in sorted(sources)}
    result={'status':'PASS_EXACT_CORRELATED_GUARD_COST','source_sha256':SOURCE_SHA,
        'runtime_sha256':RUNTIME_SHA,'composed_text_sha256':COMPOSED_SHA,
        'script_sha256':sha(__file__),'retained_receipt_bindings':RECEIPTS,
        'imported_project_python_bindings':bindings,'baseline_replay_sha256':sha(baseline_path),
        'peak_entries':285,'guard_probability_histogram':histogram,
        'expected_executed_peak_entries':{'numerator':expected.numerator,'denominator':expected.denominator},
        'expected_additional_toffolis_at_two_per_peak':547,
        'width_35_extra_toffoli_allowance_approx':float(allowance),
        'allowance_source':'Retained sampled host Toffoli-equivalent /35; unchanged synthesis margin and rotation count assumed.',
        'individual_guards':[{'source_line_1_based':i+1,'instruction':peaks[i],
                              'probability_numerator':p.numerator,'probability_denominator':p.denominator}
                             for i,p in sorted(counts.items())],
        'trace':trace,
        'scope':'Exact expectation under independent padded raw HMR outcomes, retaining correlated classical guards. This rejects independent same-guard +2-Toffoli repairs at every retained peak; it is not a lower bound for changed global encodings.'}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k in {'status','peak_entries',
        'guard_probability_histogram','expected_executed_peak_entries',
        'expected_additional_toffolis_at_two_per_peak','width_35_extra_toffoli_allowance_approx'}},indent=2))


if __name__=='__main__':main()
