"""Independent semantic check. This is NOT the Kaggle verifier or its score.

Every selected x is checked for restored input, clean scratch, and the phase
tolerance by integer inequalities. Measurement outcomes are sampled; this does
not prove all branches, arbitrary circuits, or official competition acceptance.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import hashlib
import importlib.metadata
import io
import json
import math
from pathlib import Path
import time
import kickmix as km
import numpy as np

MAX_X=3_133_452
REL_SCALE=1<<24
CHECKER_SHA256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
LOCK_PATH=Path(__file__).resolve().parents[1]/'requirements.txt'

def phase_within_tolerance(x: int, phase_half_turns) -> tuple[bool,float]:
    phase=Fraction(phase_half_turns)/2
    phase-=math.floor(phase)
    if x==1 and phase<Fraction(1,2): phase+=1
    p,q=phase.numerator,phase.denominator
    measured=p*p*x*REL_SCALE*REL_SCALE
    valid=q*q*(REL_SCALE-1)**2 <= measured <= q*q*(REL_SCALE+1)**2
    ratio=abs(float(phase)*math.sqrt(x)-1)*REL_SCALE
    return valid,ratio

def check(path: Path, *, exhaustive=False, samples=4096, batch_size=4096, seed=0):
    for label,value,minimum in [('batch_size',batch_size,1),('samples',samples,0),('seed',seed,0)]:
        if type(value) is not int or value<minimum:
            raise ValueError(f'{label} must be an integer >= {minimum}')
    if type(exhaustive) is not bool:
        raise ValueError('exhaustive must be a bool')
    started=time.perf_counter()
    circuit_bytes=path.read_bytes()
    circuit=km.Circuit.from_file(io.BytesIO(circuit_bytes))
    regs=circuit.register_data
    if set(regs)!={'x'} or len(regs['x'])!=22 or len(set(regs['x']))!=22:
        raise ValueError('Expected exactly one 22-qubit register named x')
    x_reg=regs['x']
    scratch=km.array([km.q(i) for i in range(circuit.num_qubits) if km.q(i) not in set(x_reg)])
    digest=hashlib.sha256(circuit_bytes).hexdigest()
    if exhaustive:
        xs=np.arange(1,MAX_X+1,dtype=np.int64)
    else:
        rng=np.random.default_rng(seed)
        edges={1,2,3,MAX_X,MAX_X-1,2711487,3116927}
        for e in range(22):
            for d in [-1,0,1]:
                x=(1<<e)+d
                if 1<=x<=MAX_X: edges.add(x)
        xs=np.unique(np.concatenate((np.array(sorted(edges)),rng.integers(1,MAX_X+1,size=samples,dtype=np.int64))))
    worst,worst_x,checked_count=0.0,0,0
    for chunk_no,start in enumerate(range(0,len(xs),batch_size)):
        chunk=xs[start:start+batch_size]
        sim_seed=int.from_bytes(hashlib.sha256(f'{digest}:{seed}:{chunk_no}'.encode()).digest(),'little')
        sim=km.Simulator(batch_size=len(chunk),debug_print=False,seed=sim_seed)
        sim.use_same_registers_as(circuit)
        bits=((chunk[None,:]>>np.arange(22,dtype=np.int64)[:,None])&1).astype(np.bool_)
        sim.write_across_shots(x_reg,bits)
        sim.do(circuit)
        out=sim.read_across_shots(x_reg)
        if not np.array_equal(out,bits):
            raise ValueError(f'Input not restored in chunk {chunk_no}')
        if len(scratch) and sim.read_across_shots(scratch).any():
            raise ValueError(f'Dirty scratch in chunk {chunk_no}')
        for i,x in enumerate(chunk):
            valid,ratio=phase_within_tolerance(int(x),sim.read_shot_phase(i))
            if not valid: raise ValueError(f'Phase failure at x={int(x)}, ratio={ratio}')
            if ratio>worst: worst,worst_x=ratio,int(x)
        checked_count+=len(chunk)
    if checked_count!=len(xs) or checked_count==0:
        raise ValueError('Incomplete or empty input coverage')
    stats=circuit.operation_statistics()
    return {'status':'PASS_INDEPENDENT_SEMANTIC_CHECK','official_verifier':False,'sha256':digest,'checker_sha256':CHECKER_SHA256,'requirements_sha256':hashlib.sha256(LOCK_PATH.read_bytes()).hexdigest(),'kickmix_version':importlib.metadata.version('kickmix'),'numpy_version':np.__version__,'input_count':checked_count,'domain_exhaustive':exhaustive,'measurement_draws_per_input':1,'seed':seed,'num_qubits':circuit.num_qubits,'static_toffoli_like':stats.num_toffoli_like,'static_instructions':stats.num_instructions,'worst_error_over_tolerance':worst,'worst_x':worst_x,'seconds':time.perf_counter()-started,'limits':'Measurement branches sampled once per input; no synthesis cost, official score, official acceptance, or arbitrary-context proof.'}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('circuit',type=Path)
    parser.add_argument('--exhaustive',action='store_true')
    parser.add_argument('--samples',type=int,default=4096)
    parser.add_argument('--batch-size',type=int,default=4096)
    parser.add_argument('--seed',type=int,default=0)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    result=check(args.circuit,exhaustive=args.exhaustive,samples=args.samples,batch_size=args.batch_size,seed=args.seed)
    report=json.dumps(result,indent=2)
    if args.output: args.output.write_text(report+'\n')
    print(report)
