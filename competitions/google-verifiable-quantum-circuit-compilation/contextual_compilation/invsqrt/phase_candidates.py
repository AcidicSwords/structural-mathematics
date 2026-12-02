"""Chebyshev interpolation plus finite-domain error centering for real invsqrt.

The arithmetic and cleanup primitives are from the pinned Apache-2.0 public
Taylor circuit; the original source is retained unchanged under vendor/.
No official score is produced by this research code.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import time
import numpy as np
import kickmix as km

ROOT=Path(__file__).resolve().parent
SOURCE=ROOT/'vendor/public_taylor.py'
PIN='01a7c02c4fcc701db36ed51cd10bb0bb9d851755c3d625c2422fa35afc024bdb'
MAX_X=3_133_452

def module(k,fp,degree):
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==PIN
    spec=importlib.util.spec_from_file_location('public_taylor',SOURCE)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    mod.K=k;mod.FP=fp;mod.F=fp+10;mod.W=22-k;mod.DEGREE=degree
    return mod

def evaluate(mags,nu,address,w):
    value=mags[-1,address].copy()
    for index in range(len(mags)-2,-1,-1):
        product=np.zeros_like(value)
        for bit in range(w):
            product+=((nu>>bit)&1)*(value>>(w-bit))
        value=mags[index,address]-product
        if np.any(value<0): raise ValueError('negative Horner intermediate')
    return value

def coefficients(k,fp,degree,center=True):
    lo,hi=1<<(k-2),1<<k
    nodes=(1+np.cos((2*np.arange(degree+1)+1)*math.pi/(2*(degree+1))))/2
    vand=np.vander(nodes,degree+1,increasing=True)
    grid=np.arange(lo,hi)[:,None]+nodes
    values=1/np.sqrt(grid*2.0**(2-k))
    raw=np.linalg.solve(vand,values.T)
    raw*=np.asarray([(-1)**j for j in range(degree+1)])[:,None]
    assert np.all(raw>0)
    mags=np.rint(raw*2**fp).astype(np.int64)
    shifts=np.zeros(hi-lo,dtype=np.int64)
    if center:
        w=22-k
        # All normalized 22-bit mantissas, a superset of the scored input images.
        # Center only the constant coefficient; no runtime predicate is added.
        for address in range(hi-lo):
            nu=np.arange(1<<w,dtype=np.int64)
            indices=np.full(len(nu),address,dtype=np.int64)
            value=evaluate(mags,nu,indices,w)
            ideal=2.0**fp/np.sqrt(((lo+address)*(1<<w)+nu)/2.0**20)
            errors=value-ideal
            shift=int(np.rint(-(float(errors.min())+float(errors.max()))/2))
            mags[0,address]+=shift;shifts[address]=shift
    return mags,shifts

def build(k,fp,degree,mags):
    mod=module(k,fp,degree)
    widths=[max(1,int(row.max()).bit_length()) for row in mags]
    table=mod._qrom_table(mags.tolist(),widths)
    b=km.CircuitBuilder();x=b.create_quantum_register(22,name='x');s=b.alloc_qubits(4)
    mod._xor_leading_zero_pairs(b,x,s)
    for j in range(4): b.left_rotate(x,2<<j,control=s[j])
    phase=b.alloc_qubits(fp+10)
    regs=[phase[:widths[0]]]+[b.alloc_qubits(width) for width in widths[1:]]
    target=km.array([q for reg in regs for q in reg])
    b.init_lookup(table=table,address=x[mod.W:],target=target)
    scratch=b.alloc_qubits(max(widths[:-1]))
    for j in range(degree-1,-1,-1):
        mod._mul_rows(b,False,x[:mod.W],regs[j+1],regs[j],scratch)
    b.free(scratch)
    for j in range(4): b.left_rotate(phase,1<<j,control=s[j])
    for j in range(fp+10): b.z_pow(phase[j],Fraction(2)**(j-fp-9))
    for j in range(3,-1,-1): b.right_rotate(phase,1<<j,control=s[j])
    scratch=b.alloc_qubits(max(widths[:-1]))
    for j in range(degree):
        mod._mul_rows(b,True,x[:mod.W],regs[j+1],regs[j],scratch)
    b.free(scratch)
    b.del_lookup(table=table,address=x[mod.W:],target=target)
    b.free(phase)
    for reg in regs[1:]:b.free(reg)
    for j in range(3,-1,-1): b.right_rotate(x,2<<j,control=s[j])
    mod._xor_leading_zero_pairs(b,x,s);b.free(s)
    return b.finish_circuit()

def screen(k,fp,degree,center=True,save=False):
    started=time.perf_counter();w=22-k
    mags,shifts=coefficients(k,fp,degree,center)
    worst,worst_x=0.,0;minimum_margin=math.inf
    boundaries=1<<np.arange(23,dtype=np.int64)
    for start in range(1,MAX_X+1,65536):
        xs=np.arange(start,min(start+65536,MAX_X+1),dtype=np.int64)
        s=(21-(np.searchsorted(boundaries,xs,side='right')-1))//2
        normalized=xs<<(2*s);address=(normalized>>w)-(1<<(k-2));nu=normalized&((1<<w)-1)
        value=evaluate(mags,nu,address,w)
        phase=value.astype(np.float64)*np.exp2(s-fp-10)
        ideal=1/np.sqrt(xs);error=np.abs(phase-ideal);tol=ideal*2.0**-24
        ratios=error/tol;ind=int(np.argmax(ratios))
        if ratios[ind]>worst:worst,worst_x=float(ratios[ind]),int(xs[ind])
        minimum_margin=min(minimum_margin,float(np.min(tol-error)))
    circuit=build(k,fp,degree,mags);stats=circuit.operation_statistics()
    rotations=stats.num_z_pow(min_clifford_hierarchy_level=4)
    estimate=None
    if minimum_margin>0:
        eps=math.pi*minimum_margin/rotations
        estimate=circuit.num_qubits*(stats.num_toffoli_like+(stats.num_t_like+rotations*(.56*math.log2(1/eps)+5.3))/4)
    label=f'cheb_d{degree}_k{k}_fp{fp}_center{int(center)}'
    result={'label':label,'k':k,'fp':fp,'degree':degree,'center':center,'model_worst_error_over_tolerance':worst,'worst_x':worst_x,'min_phase_margin':minimum_margin,'qubits':circuit.num_qubits,'toffoli_like':stats.num_toffoli_like,'t_like':stats.num_t_like,'rotations':rotations,'q_toffoli_proxy':circuit.num_qubits*stats.num_toffoli_like,'paper_cost_estimate':estimate,'official_score':None,'coefficient_widths':[int(row.max()).bit_length() for row in mags],'constant_adjustment_range':[int(shifts.min()),int(shifts.max())],'seconds':time.perf_counter()-started}
    if save:
        output=ROOT/'outputs'/f'{label}.kmb';circuit.to_file(output,format='kmb')
        result['circuit_sha256']=hashlib.sha256(output.read_bytes()).hexdigest()
        result['generator_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        result['coefficient_sha256']=hashlib.sha256(mags.tolist().__repr__().encode()).hexdigest()
        (ROOT/'outputs'/f'{label}.coefficients.json').write_text(json.dumps({'magnitudes':mags.tolist(),'centering_shifts':shifts.tolist()},indent=2)+'\n')
        (ROOT/'outputs'/f'{label}.build.json').write_text(json.dumps(result,indent=2)+'\n')
    return result

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--k',type=int);parser.add_argument('--fp',type=int);parser.add_argument('--degree',type=int);parser.add_argument('--uncentered',action='store_true');parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    if args.k is not None:
        print(json.dumps(screen(args.k,args.fp,args.degree,not args.uncentered,args.save),indent=2))
    else:
        cases=[(8,29,2),(8,28,2),(9,27,2),(9,28,2),(7,28,3),(7,27,3),(6,29,3),(6,28,3)]
        results=[]
        for k,fp,degree in cases:
            result=screen(k,fp,degree);results.append(result);print(json.dumps(result),flush=True)
        (ROOT/'evidence/parameter_screen.json').write_text(json.dumps({'status':'MODEL_SCREEN_ONLY','cases':results},indent=2)+'\n')
