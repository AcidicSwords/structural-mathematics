"""Acquire actual fine-rotation functions and exact64-bit phase residuals.

The unchanged repository fixed-record interpreter executes every legal input.
Discovery coefficients remain untrusted until the unchanged exact two-checker
certificate accepts the emitted complete circuit.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import hashlib
import inspect
import json
from pathlib import Path
import sys
import time

import numpy as np

COMPETITION=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(COMPETITION/'contextual_compilation/invsqrt'))
import check_exact_phase as exact
import kickmix

BASELINE='19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1'
RUNTIME='c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e'


def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--circuit',type=Path,required=True)
    p.add_argument('--host',type=Path,required=True)
    p.add_argument('--work',type=Path,required=True)
    a=p.parse_args();started=time.monotonic()
    assert sha(a.circuit)==BASELINE and sha(kickmix.__file__)==RUNTIME
    c=kickmix.Circuit.from_file(a.circuit);text=str(c);lines=text.splitlines()
    fine=[]
    for index,line in enumerate(lines):
        t=line.split()
        if t and t[0]=='Z_POW' and Fraction(t[2])%Fraction(1,4):
            fine.append({'line':index,'text':line,'turns':str(Fraction(t[2])/2)})
    values=[];original=exact.DyadicPhase.add
    def record(self,mask,amount):
        caller=inspect.currentframe().f_back
        tokens=caller.f_locals.get('tokens',[])
        if tokens and tokens[0]=='Z_POW' and Fraction(tokens[2])%Fraction(1,4):values.append(mask)
        return original(self,mask,amount)
    exact.DyadicPhase.add=record
    try:phase,summary=exact.execute_zero_record(text,qubit_count=c.num_qubits,bit_count=c.num_bits,
                                                input_qubits=[int(str(q)[1:]) for q in c.register_data['x']])
    finally:exact.DyadicPhase.add=original
    assert len(values)==len(fine)
    n=exact.MAX_X
    def unpack(value):return np.unpackbits(np.frombuffer(value.to_bytes((n+7)//8,'little'),dtype=np.uint8),bitorder='little')[:n]
    features=np.column_stack([unpack(mask)for mask in values])
    actual=np.zeros(n,dtype=np.uint64);shift=phase.width-64
    if shift<0:raise ValueError('Expected high precision dyadic circuit')
    for j in range(64):actual|=unpack(phase.bits[j+shift]).astype(np.uint64)<<np.uint64(j)
    if shift:actual+=unpack(phase.bits[shift-1]).astype(np.uint64)
    import importlib.util
    spec=importlib.util.spec_from_file_location('official_inverse_for_features',a.host)
    host=importlib.util.module_from_spec(spec);sys.modules[spec.name]=host;spec.loader.exec_module(host)
    definition=host.ProblemSpecInvSqrt.for_n_p(10)
    reference,tolerance=host.reference_values(definition,np.arange(1,n+1,dtype=np.uint64))
    error=(actual-reference).view(np.int64)
    assert np.all(np.abs(error)<=tolerance)
    a.work.mkdir(parents=True,exist_ok=True)
    output=a.work/'actual_phase_features.npz'
    np.savez_compressed(output,features=features,error_units=error,tolerance_units=tolerance)
    receipt={'status':'ACTUAL_COMPLETE_INPUT_FEATURE_CHART','source_sha256':BASELINE,'runtime_sha256':RUNTIME,
             'host_sha256':sha(a.host),'interpreter_sha256':sha(exact.__file__),'script_sha256':sha(__file__),
             'artifact_sha256':sha(output),'input_count':n,'fine_rotations':fine,'feature_shape':list(features.shape),
             'phase_denominator_bits':phase.width,'elapsed_seconds':time.monotonic()-started,
             'scope':'Fixed zero-record feature acquisition; emitted candidates additionally need all-record certification.'}
    (a.work/'feature_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:v for k,v in receipt.items()if k!='fine_rotations'}),flush=True)


if __name__=='__main__':main()
