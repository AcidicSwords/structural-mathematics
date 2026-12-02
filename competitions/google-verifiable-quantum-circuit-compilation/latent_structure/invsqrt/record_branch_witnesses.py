"""Exact actual-input obstructions to record-controlled local free rewrites.

Discovery uses a legal input subset, but a finite contradictory subset proves
nonmembership on the full input domain. Each certificate fixes a reachable raw
measurement record, so arbitrary Boolean functions of all causal records cannot
evade it. This is a local grammar obstruction, not a circuit lower bound.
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
from reachable_gate_rewrite import km, digest, trace_program


def support(poly):
    answer = 0
    for m in poly:
        answer |= m
    return answer


def classical_at(poly, assignment):
    return sum((m & assignment) == m for m in poly) & 1


def quantum_at(poly, assignment):
    answer = 0
    for m, coefficient in poly.items():
        if m & assignment == m:
            answer ^= coefficient
    return answer


def dual_witness(target, columns):
    """Return y with y.columns=0, y.target=1, or None if target is in span."""
    basis = {}
    for column in columns:
        value = column
        while value:
            k = value.bit_length()-1
            if k not in basis:
                basis[k] = value
                break
            value ^= basis[k]
    residual = target
    while residual:
        k = residual.bit_length()-1
        if k not in basis:
            break
        residual ^= basis[k]
    if not residual:
        return None, len(basis)
    witness = 1 << (residual.bit_length()-1)
    for k in sorted(basis):
        if (witness & basis[k]).bit_count() & 1:
            witness ^= 1 << k
    if not ((witness & target).bit_count() & 1):
        raise AssertionError('dual target pairing')
    if any((witness & column).bit_count() & 1 for column in columns):
        raise AssertionError('dual column pairing')
    return witness, len(basis)


def branch_problem(op, ids, q, domain):
    if op == 'CCX':
        target, excluded = q[ids[0]] & q[ids[1]], {ids[2]}
    elif op == 'CSWAP':
        target, excluded = q[ids[0]] & (q[ids[1]] ^ q[ids[2]]), set(ids[1:])
    else:
        target, excluded = q[ids[0]] & q[ids[1]] & q[ids[2]], set()
    columns = [domain] + [value for i,value in enumerate(q) if i not in excluded]
    if op == 'CCZ':
        columns += [a & b for a,b in itertools.combinations(q,2)]
    return target, columns


def discover(source, inputs):
    circuit = km.Circuit.from_file(io.BytesIO(source.read_bytes()))
    engine = base.load_checker().Engine((1 << len(inputs))-1)
    census, witnesses, unresolved = Counter(), [], []
    peak_relevant = 0

    def tap(state):
        nonlocal peak_relevant
        fields = state.line.split()
        if not fields or fields[0] not in {'CCX','CSWAP','CCZ'}:
            return
        op,args = fields[0],fields[1:]
        census['static_paid_instructions'] += 1
        guard = state.active
        if 'if' in args:
            guard = engine.cmul(guard,state.classical[int(args[-1][1:])])
            args = args[:-2]
        if not guard:
            census['identically_false_guards'] += 1
            return
        ids = [int(item[1:]) for item in args]
        relevant = support(guard)
        for value in state.quantum:
            relevant |= support(value)
        record_ids = [i for i in range(state.fresh_outcomes) if relevant >> i & 1]
        peak_relevant = max(peak_relevant,len(record_ids))
        census[op+'_active'] += 1
        for record in range(1 << len(record_ids)):
            assignment = sum(1 << variable for j,variable in enumerate(record_ids) if record >> j & 1)
            if not classical_at(guard,assignment):
                continue
            q = [quantum_at(value,assignment) for value in state.quantum]
            target,columns = branch_problem(op,ids,q,state.domain)
            y,rank = dual_witness(target,columns)
            census['record_branches_examined'] += 1
            if y is None:
                continue
            examples = [x for i,x in enumerate(inputs) if y >> i & 1]
            witnesses.append({'line':state.start_index,'instruction':state.line,
                              'record_ones_hex':hex(assignment),
                              'record_count':state.fresh_outcomes,
                              'inputs':examples,'column_rank_on_discovery_inputs':rank})
            census[op+'_certificates'] += 1
            return
        unresolved.append({'line':state.start_index,'instruction':state.line})

    trace = trace_program(str(circuit),qubit_count=circuit.num_qubits,bit_count=circuit.num_bits,
                          input_qubits=[int(str(q)[1:]) for q in circuit.register_data['x']],
                          input_values=inputs,on_cut=tap,max_seconds=600)
    return {'format':'record-branch-local-grammar-obstructions-v1',
            'source_sha256':digest(source),'canonical_text_sha256':trace['canonical_text_sha256'],
            'discovery_program_sha256':digest(__file__),
            'kickmix_module_sha256':digest(km.__file__),
            'checker_sha256':trace['checker_sha256'],'helper_sha256':trace['helper_sha256'],
            'trace_source_sha256':trace['trace_source_sha256'],
            'discovery_input_count':len(inputs),
            'maximum_relevant_record_variables':peak_relevant,
            'census':dict(census),'witnesses':witnesses,'unresolved':unresolved,
            'trace':trace}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',type=Path,default=base.DEFAULT_SOURCE)
    ap.add_argument('--output',type=Path,default=base.HERE/'record_branch.witnesses.json')
    args = ap.parse_args()
    inputs = set(range(1,4097))
    inputs.update(random.Random(20261203).sample(range(1,3_133_453),2048))
    for e in range(22):
        for delta in range(-8,9):
            value = (1 << e)+delta
            if 1 <= value <= 3_133_452:
                inputs.add(value)
    inputs.add(3_133_452)
    result = discover(args.source,sorted(inputs))
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in {'witnesses','trace'}},indent=2))


if __name__ == '__main__':
    main()
