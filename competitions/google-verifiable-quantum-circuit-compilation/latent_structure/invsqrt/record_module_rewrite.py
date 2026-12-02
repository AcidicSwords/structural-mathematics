"""Rewrite using live quantum wires with causal classical-record coefficients.

The admitted coefficient dictionary contains1 and every currently live
classical bit whose record support occurs in the current quantum state/guard.
All-record polynomial identities are proposed on actual input samples and
accepted only by the unchanged full-domain composite checker.
"""
from __future__ import annotations
import argparse
from collections import Counter
import io
import itertools
import json
from pathlib import Path
import random
import time

import reachable_gate_rewrite as base
from reachable_gate_rewrite import km, load_checker, trace_program, digest


def support(poly):
    result = 0
    for monomial in poly:
        result |= monomial
    return result


def propose(path, values, *, classical_products=False):
    circuit = km.Circuit.from_file(io.BytesIO(path.read_bytes()))
    canonical = str(circuit)
    engine = load_checker().Engine((1 << len(values))-1)
    census = Counter()
    hits = []
    maximum_coefficients = maximum_record_support = 0

    def tap(state):
        nonlocal maximum_coefficients,maximum_record_support
        parts = state.line.split()
        if not parts or parts[0] not in {'CCX','CCZ','CSWAP'}:
            return
        op, args = parts[0], parts[1:]
        condition, inline = state.active, None
        if 'if' in args:
            inline = int(args[-1][1:])
            condition = engine.cmul(condition,state.classical[inline])
            args = args[:-2]
        if not condition:
            census['false_guards'] += 1
            return
        ids = [int(s[1:]) for s in args]
        q = state.quantum
        relevant = support(condition)
        for poly in q:
            relevant |= support(poly)
        maximum_record_support = max(maximum_record_support,relevant.bit_count())
        coefficients = [((),frozenset({0}))]
        seen = {frozenset(),frozenset({0})}
        for i,value in enumerate(state.classical):
            if value not in seen and not support(value) & ~relevant:
                seen.add(value)
                coefficients.append(((i,),value))
        if classical_products:
            initial = coefficients[1:]
            for (ia,a),(ib,b) in itertools.combinations(initial,2):
                value = engine.cmul(a,b)
                if value not in seen:
                    seen.add(value)
                    coefficients.append((ia+ib,value))
        maximum_coefficients = max(maximum_coefficients,len(coefficients))
        if op == 'CCX':
            function = engine.qmul(q[ids[0]],q[ids[1]])
            excluded = {ids[2]}
        elif op == 'CSWAP':
            function = engine.qmul(q[ids[0]],base.xor(q[ids[1]],q[ids[2]]))
            excluded = {ids[1],ids[2]}
        else:
            function = engine.qmul(engine.qmul(q[ids[0]],q[ids[1]]),q[ids[2]])
            excluded = set()
        target = engine.controlled(condition,function)
        qterms = [((),{0:state.domain})]
        qterms += [((i,),value) for i,value in enumerate(q) if i not in excluded]
        if op == 'CCZ':
            qterms += [((a,b),engine.qmul(q[a],q[b]))
                       for a,b in itertools.combinations(range(circuit.num_qubits),2)]
        labels, columns, unique = [],[],set()
        for cbits, coefficient in coefficients:
            guard = engine.cmul(condition,coefficient)
            if not guard:
                continue
            for factors, value in qterms:
                column = engine.controlled(guard,value)
                key = tuple(sorted(column.items()))
                if not column or key in unique:
                    continue
                unique.add(key)
                labels.append((cbits,factors))
                columns.append(column)
        expression,rank = base.solve(target,columns)
        census[op+'_tested'] += 1
        if expression is None:
            census[op+'_outside_record_module_dictionary'] += 1
            return
        selected = [labels[i] for i in range(len(labels)) if expression >> i & 1]
        check = {}
        for i in range(len(labels)):
            if expression >> i & 1:
                check = base.xor(check,columns[i])
        if check != target:
            raise AssertionError('record-module identity did not replay')
        emitted = []
        for cbits,factors in selected:
            emitted += [f'PUSH_CONDITION if b{i}' for i in cbits]
            if op == 'CCX':
                lines = [f'X q{ids[2]}' if not factors else f'CX q{factors[0]} q{ids[2]}']
            elif op == 'CSWAP':
                lines = [f'X q{t}' if not factors else f'CX q{factors[0]} q{t}' for t in ids[1:]]
            else:
                lines = ['NEG' if not factors else ('Z' if len(factors)==1 else 'CZ')+' '+' '.join(f'q{i}' for i in factors)]
            if inline is not None:
                lines = [line+f' if b{inline}' for line in lines]
            emitted += lines+['POP_CONDITION']*len(cbits)
        hits.append({'line_number':state.start_index,'source_instruction':state.line,
                     'replacement_instructions':emitted,'expression':selected,
                     'record_dictionary_size':len(coefficients),'linear_rank':rank,'op':op})
        print(json.dumps({'hit':state.start_index,'op':op,'replacement':emitted}),flush=True)

    trace = trace_program(canonical,qubit_count=circuit.num_qubits,bit_count=circuit.num_bits,
                          input_qubits=[int(str(q)[1:]) for q in circuit.register_data['x']],
                          input_values=values,on_cut=tap,max_seconds=600)
    return {'status':'PROPOSAL_ONLY','source_sha256':digest(path),'program_sha256':digest(__file__),
            'linear_solver_sha256':digest(Path(base.__file__)),
            'input_count':len(values),'sample_inputs':values,'classical_products':classical_products,
            'maximum_relevant_record_variables':maximum_record_support,
            'maximum_coefficient_dictionary':maximum_coefficients,
            'census':dict(census),'hits':hits,'trace':trace},circuit


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',type=Path,default=base.DEFAULT_SOURCE)
    ap.add_argument('--output',type=Path,default=base.HERE/'record_module')
    ap.add_argument('--classical-products',action='store_true')
    ap.add_argument('--random-inputs',type=int,default=2048)
    args = ap.parse_args()
    values = set(range(1,4097))
    values.update(random.Random(20261203).sample(range(1,3_133_453),args.random_inputs))
    for e in range(22):
        for delta in range(-8,9):
            v = (1 << e)+delta
            if 1 <= v <= 3_133_452:
                values.add(v)
    values.add(3_133_452)
    report,circuit = propose(args.source,sorted(values),classical_products=args.classical_products)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.with_suffix('.proposals.json').write_text(json.dumps(report,indent=2)+'\n')
    result = {k:v for k,v in report.items() if k not in {'sample_inputs','hits','trace'}}
    result['proposal_count'] = len(report['hits'])
    if report['hits']:
        candidate = base.emit(circuit,report['hits'])
        output = args.output.with_suffix('.kmb')
        candidate.to_file(output,format='kmb')
        try:
            result['certificate'] = base.certify_invsqrt.certify(output)
            result['before'] = base.exact_gate_cost(args.source)
            result['after'] = base.exact_gate_cost(output)
            result['status'] = 'PASS_FULL_DOMAIN_ALL_RECORDS'
        except (ValueError,RuntimeError) as exc:
            result['status'] = 'REJECTED_BY_EXACT_CERTIFICATE'
            result['error'] = str(exc)
            output.unlink()
    else:
        result['status'] = 'NO_RECORD_COEFFICIENT_REPLACEMENTS'
    args.output.with_suffix('.result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in {'certificate','before','after'}},indent=2))


if __name__ == '__main__':
    main()
