"""Replay finite dual certificates without running the discovery solver.

For each source gate a fixed, causal record and a finite set of legal inputs
annihilate every admitted free-generator function but not the desired function.
Consequently no replacement in the stated local grammar can work on the full
contest domain, even with arbitrary record-dependent coefficients.
"""
from __future__ import annotations
import argparse
from collections import Counter
import copy
import hashlib
import io
import itertools
import json
from pathlib import Path
import time

import reachable_gate_rewrite as runtime

SOURCE_SHA256 = '4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09'
KICKMIX_SHA256 = 'd965e0ad42e7e3a147d4b28d6971a517f772dd79795cfc364be2fe9ffe3a7b80'


def require(condition,message):
    if not condition:
        raise ValueError(message)


def evaluate_polynomial(polynomial,record):
    answer = 0
    for monomial,coefficient in polynomial.items():
        if monomial & record == monomial:
            answer ^= coefficient
    return answer


def evaluate_classical(polynomial,record):
    answer = 0
    for monomial in polynomial:
        if monomial & record == monomial:
            answer ^= 1
    return answer


def metadata(document,source):
    require(document['format']=='record-branch-local-grammar-obstructions-v1','format')
    require(runtime.digest(source)==document['source_sha256']==SOURCE_SHA256,'source hash')
    require(runtime.digest(runtime.km.__file__)==document['kickmix_module_sha256']==KICKMIX_SHA256,
            'Kickmix runtime hash')
    require(not document['unresolved'],'unresolved gates')
    lines = [entry['line'] for entry in document['witnesses']]
    require(len(set(lines))==len(lines),'duplicate gate')
    for entry in document['witnesses']:
        values = entry['inputs']
        require(values and len(values)==len(set(values)),'empty/duplicate input witness')
        require(all(type(x) is int and 1 <= x <= 3_133_452 for x in values),'input domain')


def check_equations(entry,parsed,positions):
    instruction,record_count,op,ids,q,guard_ok,record = parsed
    require(entry['instruction']==instruction,'source instruction')
    require(entry['record_count']==record_count,'causal record count')
    require(int(entry['record_ones_hex'],16)==record,'record changed')
    require(0 <= record < 1 << record_count,'noncausal record')
    require(guard_ok,'inactive record')
    mask = sum(1 << positions[x] for x in entry['inputs'])
    parity = lambda value: (value & mask).bit_count() & 1
    require(not(len(entry['inputs']) & 1),'constant generator not annihilated')
    if op=='CCX':
        excluded = {ids[2]}
        desired = q[ids[0]] & q[ids[1]]
    elif op=='CSWAP':
        excluded = set(ids[1:])
        desired = q[ids[0]] & (q[ids[1]] ^ q[ids[2]])
    else:
        excluded = set()
        desired = q[ids[0]] & q[ids[1]] & q[ids[2]]
    require(all(not parity(value) for i,value in enumerate(q) if i not in excluded),
            'linear generator not annihilated')
    if op=='CCZ':
        require(all(not parity(a & b) for a,b in itertools.combinations(q,2)),
                'quadratic generator not annihilated')
    require(parity(desired)==1,'desired function annihilated')


def certify(source,witness_file):
    started = time.perf_counter()
    document = json.loads(witness_file.read_text())
    metadata(document,source)
    circuit = runtime.km.Circuit.from_file(io.BytesIO(source.read_bytes()))
    canonical = str(circuit)
    require(hashlib.sha256(canonical.encode()).hexdigest()==document['canonical_text_sha256'],
            'canonical source hash')
    inputs = sorted({x for entry in document['witnesses'] for x in entry['inputs']})
    positions = {x:i for i,x in enumerate(inputs)}
    entries = {entry['line']:entry for entry in document['witnesses']}
    captured,census = {},Counter()
    engine = runtime.load_checker().Engine((1 << len(inputs))-1)

    def tap(state):
        fields = state.line.split()
        if not fields or fields[0] not in {'CCX','CSWAP','CCZ'}:
            return
        op,args = fields[0],fields[1:]
        # Determine false guards exactly in the frozen record algebra.
        guard = state.active
        if 'if' in args:
            inline = state.classical[int(args[-1][1:])]
            guard = engine.cmul(guard,inline)
            args = args[:-2]
        census['static_paid_instructions'] += 1
        if not guard:
            census['identically_false_guards'] += 1
            require(state.start_index not in entries,'certificate for false guard')
            return
        require(state.start_index in entries,'missing active-gate certificate')
        entry = entries[state.start_index]
        record = int(entry['record_ones_hex'],16)
        ids = [int(s[1:]) for s in args]
        q = [evaluate_polynomial(value,record) for value in state.quantum]
        parsed = (state.line,state.fresh_outcomes,op,ids,q,
                  evaluate_classical(guard,record),record)
        check_equations(entry,parsed,positions)
        captured[state.start_index] = parsed
        census[op+'_certificates'] += 1

    trace = runtime.trace_program(canonical,qubit_count=circuit.num_qubits,bit_count=circuit.num_bits,
                                 input_qubits=[int(str(q)[1:]) for q in circuit.register_data['x']],
                                 input_values=inputs,on_cut=tap,max_seconds=600)
    require(set(captured)==set(entries),'orphan certificates')
    for name in ('checker_sha256','helper_sha256','trace_source_sha256'):
        require(document[name]==trace[name],name)
    for name,value in census.items():
        require(document['census'][name]==value,'census '+name)

    refused = []
    def bad(name,mutate,check):
        altered = copy.deepcopy(document)
        mutate(altered)
        try:
            check(altered)
        except (ValueError,KeyError):
            refused.append(name)
            return
        raise AssertionError('corrupt certificate was accepted: '+name)
    check_meta = lambda d: metadata(d,source)
    bad('source hash',lambda d:d.__setitem__('source_sha256','0'*64),check_meta)
    bad('Kickmix hash',lambda d:d.__setitem__('kickmix_module_sha256','0'*64),check_meta)
    bad('outside actual domain',lambda d:d['witnesses'][0]['inputs'].__setitem__(0,0),check_meta)
    bad('duplicate input',lambda d:d['witnesses'][0]['inputs'].append(d['witnesses'][0]['inputs'][0]),check_meta)
    first = document['witnesses'][0]
    check_first = lambda d:check_equations(d['witnesses'][0],captured[first['line']],positions)
    bad('altered source instruction',lambda d:d['witnesses'][0].__setitem__('instruction','CCX q0 q1 q2'),check_first)
    bad('future record bit',lambda d:d['witnesses'][0].__setitem__('record_ones_hex',hex(1 << first['record_count'])),check_first)
    bad('truncated parity witness',lambda d:d['witnesses'][0]['inputs'].pop(),check_first)
    bad('wrong causal record count',lambda d:d['witnesses'][0].__setitem__('record_count',first['record_count']+1),check_first)

    return {'status':'PASS_EXACT_LOCAL_GRAMMAR_OBSTRUCTIONS',
            'source_sha256':SOURCE_SHA256,'witness_sha256':runtime.digest(witness_file),
            'checker_program_sha256':runtime.digest(__file__),
            'kickmix_module_sha256':KICKMIX_SHA256,
            'witness_count':len(entries),'distinct_actual_inputs':len(inputs),
            'largest_witness_input_count':max(len(e['inputs']) for e in entries.values()),
            'census':dict(census),'corruptions_refused':refused,'trace':trace,
            'scope':'One-gate target-preserving affine XOR updates; CCZ diagonal NEG/Z/CZ grammar. '
                    'Arbitrary causal-record coefficients allowed. No arbitrary Clifford or multi-gate lower bound.',
            'new_circuit':False,'priced_gate_improvement':0,
            'seconds':time.perf_counter()-started}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',type=Path,default=runtime.DEFAULT_SOURCE)
    ap.add_argument('--witnesses',type=Path,default=runtime.HERE/'record_branch.witnesses.json')
    ap.add_argument('--output',type=Path,default=runtime.HERE/'record_branch.certificate.json')
    args = ap.parse_args()
    result = certify(args.source,args.witnesses)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
