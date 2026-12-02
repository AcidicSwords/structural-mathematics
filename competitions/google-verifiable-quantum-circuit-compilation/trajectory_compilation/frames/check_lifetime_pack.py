"""Independent exact branch-map checks for the lifetime compiler.

These small cases test compiler semantics, not a performance benchmark.
Every declared input and every padded measurement record is enumerated.
The reference works directly with integers and rational multiples of pi.
"""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import tempfile


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


CASES = {
    "successive_product_lifetimes": """APPEND_TO_REGISTER q7 r0
APPEND_TO_REGISTER q2 r0
APPEND_TO_REGISTER q9 r0
REGISTER r0 "data"
CCX q7 q2 q21
CX q21 q9
HMR q21 b0
CZ q7 q2 if b0
CCX q7 q9 q22
CX q22 q2
HMR q22 b1
CZ q7 q9 if b1
""",
    "registered_storage_reuse": """APPEND_TO_REGISTER q4 r0
APPEND_TO_REGISTER q8 r0
REGISTER r0 "data"
CX q4 q19
HMR q4 b0
Z q19 if b0
CCX q19 q8 q25
Z q25
HMR q25 b1
CZ q19 q8 if b1
CX q19 q4
HMR q19 b2
Z q4 if b2
""",
    "moving_swap_names": """APPEND_TO_REGISTER q9 r0
APPEND_TO_REGISTER q1 r0
REGISTER r0 "data"
SWAP q9 q20
CX q20 q21
SWAP q1 q21
CZ q1 q20
HMR q21 b0
Z q1 if b0
SWAP q9 q20
""",
    "frozen_outer_guard": """APPEND_TO_REGISTER q7 r0
APPEND_TO_REGISTER q3 r0
REGISTER r0 "data"
APPEND_TO_REGISTER b0 r1
REGISTER r1 "flag"
PUSH_CONDITION if b0
BIT_STORE0 b0
CX q7 q17
CZ q17 q3
HMR q17 b1
Z q7 if b1
POP_CONDITION
""",
    "nested_false_and_conditional_measurement": """APPEND_TO_REGISTER q2 r0
REGISTER r0 "data"
APPEND_TO_REGISTER b0 r1
REGISTER r1 "flag"
BIT_STORE0 b3
PUSH_CONDITION if b3
HMR q2 b1
BIT_STORE1 b2
POP_CONDITION
CX q2 q17
HMR q17 b4 if b0
Z q2 if b4
BIT_INVERT b0
HMR q17 b5 if b0
Z q2 if b5
""",
    "affine_cancellation": """APPEND_TO_REGISTER q7 r0
APPEND_TO_REGISTER q4 r0
REGISTER r0 "data"
CX q7 q20
CX q4 q20
CX q7 q20
CX q4 q20
CCX q7 q4 q30
HMR q30 b0
CZ q7 q4 if b0
X q31
X q31
R q31
""",
    "equal_controls_and_constant_one": """APPEND_TO_REGISTER q3 r0
REGISTER r0 "data"
CX q3 q10
CCX q3 q10 q11
CX q3 q11
X q12
CCX q3 q12 q13
CX q3 q13
X q12
CX q3 q10
""",
    "zero_registered_outputs": """APPEND_TO_REGISTER q2 r0
APPEND_TO_REGISTER q7 r0
REGISTER r0 "data"
SWAP q2 q20
SWAP q7 q21
HMR q20 b0
HMR q21 b1
""",
    "all_phase_types_and_conditional_swaps": """APPEND_TO_REGISTER q3 r0
APPEND_TO_REGISTER q7 r0
APPEND_TO_REGISTER q9 r0
REGISTER r0 "data"
APPEND_TO_REGISTER b0 r1
REGISTER r1 "flag"
SWAP q3 q20 if b0
SWAP q3 q20 if b0
CSWAP q3 q7 q9
CSWAP q3 q7 q9
CCZ q3 q7 q9 if b0
Z_POW q3 0.25
NEG if b0
HMR q30 b1
""",
}

CASES['affine_rebasing'] = (
    'APPEND_TO_REGISTER q3 r0\nAPPEND_TO_REGISTER q7 r0\nREGISTER r0 "data"\n'
    + 'CCX q3 q7 q20\nCX q20 q21\nCX q20 q21\n' * 5000
    + 'R q20\nR q21\n'
)


def parse(text):
    ops=[];regs={};nbit=0;all_q=set()
    for line in text.splitlines():
        t=line.split()
        if not t:continue
        if t[0]=="REGISTER":continue
        if t[0]=="APPEND_TO_REGISTER":
            regs.setdefault(t[2],[]).append(t[1]);continue
        guard=None
        if len(t)>2 and t[-2]=="if":guard=int(t[-1][1:]);t=t[:-2]
        for x in t[1:]:
            if x.startswith('b'):nbit=max(nbit,int(x[1:])+1)
            elif x.startswith('q'):all_q.add(int(x[1:]))
        if guard is not None:nbit=max(nbit,guard+1)
        ops.append((t[0],t[1:],guard))
    for values in regs.values():
        for x in values:
            if x.startswith('b'):nbit=max(nbit,int(x[1:])+1)
            else:all_q.add(int(x[1:]))
    return ops,regs,nbit,all_q


def run(program, inputs, record):
    ops,regs,nbit,all_q=program
    q=0;b=[0]*nbit;phase=Fraction();measurements=0;stack=[True]
    for name,values in regs.items():
        for token,val in zip(values,inputs[name],strict=True):
            if token[0]=='q':q|=val<<int(token[1:])
            else:b[int(token[1:])]=val
    read=lambda token: (q>>int(token[1:]))&1
    for op,args,guard in ops:
        active=stack[-1] and (guard is None or bool(b[guard]))
        if op=='PUSH_CONDITION':stack.append(active);continue
        if op=='POP_CONDITION':stack.pop();continue
        if not active:continue
        if op=='BIT_STORE0':b[int(args[0][1:])]=0
        elif op=='BIT_STORE1':b[int(args[0][1:])]=1
        elif op=='BIT_INVERT':b[int(args[0][1:])]^=1
        elif op=='X':q^=1<<int(args[0][1:])
        elif op=='CX':q^=read(args[0])<<int(args[1][1:])
        elif op=='CCX':q^=(read(args[0])&read(args[1]))<<int(args[2][1:])
        elif op in {'SWAP','CSWAP'}:
            if op=='SWAP' or read(args[0]):
                a,c=args[-2:];delta=read(a)^read(c)
                q^=(delta<<int(a[1:]))|(delta<<int(c[1:]))
        elif op in {'Z','CZ','CCZ'}:
            value=1
            for token in args:value&=read(token)
            phase+=value
        elif op=='Z_POW':phase+=read(args[0])*Fraction(args[1])
        elif op=='NEG':phase+=1
        elif op=='HMR':
            m=record[measurements];measurements+=1
            phase+=m*read(args[0]);q&=~(1<<int(args[0][1:]));b[int(args[1][1:])]=m
        elif op=='R':
            assert read(args[0])==0,('invalid reset',op,args)
        else:raise ValueError(op)
    outputs={name:tuple(read(t) if t[0]=='q' else b[int(t[1:])] for t in values) for name,values in regs.items()}
    declared={int(t[1:]) for values in regs.values() for t in values if t[0]=='q'}
    garbage=tuple(sorted(i for i in all_q-declared if q>>i&1))
    # All final undeclared wires in these cases must be zero. This also
    # checks compiler-created scratch, not just the declared output.
    assert not garbage,garbage
    return outputs,phase%2,tuple(b),measurements


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compiler',type=Path,required=True)
    p.add_argument('--receipt',type=Path,required=True)
    a=p.parse_args();results=[];checks=0
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        for name,text in CASES.items():
            source=root/(name+'.kmx');source.write_text(text)
            original=parse(text)
            input_keys=[(reg,j) for reg,tokens in original[1].items() for j in range(len(tokens))]
            max_hmr=sum(op=='HMR' for op,_,_ in original[0])
            for mode in ('literal','affine'):
                output=root/(name+'-'+mode+'.kmx')
                command=[str(a.compiler),str(source),str(output)]+(['--affine'] if mode=='affine' else [])
                report=json.loads(subprocess.check_output(command,text=True))
                compiled=parse(output.read_text());count=0
                for values in itertools.product(range(2),repeat=len(input_keys)):
                    data={reg:[0]*len(tokens) for reg,tokens in original[1].items()}
                    for (reg,j),value in zip(input_keys,values,strict=True):data[reg][j]=value
                    for records in itertools.product(range(2),repeat=max_hmr):
                        x=run(original,data,records);y=run(compiled,data,records)
                        # Trailing unused classical bits are semantically zero.
                        bx=x[2]+(0,)*max(0,len(y[2])-len(x[2]))
                        by=y[2]+(0,)*max(0,len(x[2])-len(y[2]))
                        assert (x[0],x[1],bx,x[3])==(y[0],y[1],by,y[3]),(name,mode,data,records,x,y)
                        count+=1
                if name=='affine_rebasing' and mode=='affine':assert report['affine_rebases']>0
                checks+=count;results.append({'case':name,'mode':mode,'checked_branches':count,'packing':report,
                                             'source_sha256':sha(source),'emitted_sha256':sha(output),
                                             'source':text if len(text)<8192 else 'Generated verbatim by CASES in this checker.',
                                             'emitted':output.read_text() if output.stat().st_size<8192 else 'Regenerated by the bound compiler.'})
    result={'status':'PASS_EXACT_BRANCH_MAPS','branch_comparisons':checks,'cases':results,
            'compiler_sha256':sha(a.compiler),'checker_sha256':sha(__file__),
            'scope':'Exact small semantic tests, not evidence of a complete workload speedup or quantum score gain.'}
    a.receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='cases'}))


if __name__=='__main__':main()
