"""Independent bounded semantic audit of the trajectory frame compiler.

Small generated cases are compiler regressions, not performance workloads.
The actual DQI block check uses every one of its 4096 arbitrary prefix inputs
and both local measurement outcomes; it is not a full DQI host replay.
"""
from __future__ import annotations
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
FRAMES=HERE.parent/'frames'
sys.path.insert(0,str(FRAMES))
import contextual_multi as multi


def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def scalar_linear(row,value):return (row&value).bit_count()&1
def columns(n):return [sum(1<<x for x in range(1<<n)if x>>j&1)for j in range(n)]
def scalar_lines(lines,initial,outcome=0):
    """Separate integer-state interpreter; phase is exact modulo two."""
    q=dict(initial);b={};stack=[True];phase=0;measurements=0
    for line in lines:
        parts=line.split()
        if not parts:continue
        op=parts[0];args=parts[1:];guard=None
        if len(args)>=2 and args[-2]=='if':guard=int(args[-1][1:]);args=args[:-2]
        active=stack[-1] and (guard is None or b.get(guard,0))
        if op=='PUSH_CONDITION':stack.append(active);continue
        if op=='POP_CONDITION':assert len(stack)>1;stack.pop();continue
        if not active:continue
        ids=[int(t[1:])for t in args if t.startswith('q')]
        val=lambda i:q.get(ids[i],0)
        if op=='X':q[ids[0]]=val(0)^1
        elif op=='CX':q[ids[1]]=val(1)^val(0)
        elif op=='CCX':q[ids[2]]=val(2)^(val(0)&val(1))
        elif op=='SWAP':q[ids[0]],q[ids[1]]=val(1),val(0)
        elif op=='CSWAP':
            if val(0):q[ids[1]],q[ids[2]]=val(2),val(1)
        elif op in {'Z','CZ','CCZ','NEG'}:
            t=1
            for j in range(len(ids)):t&=val(j)
            phase^=t
        elif op=='HMR':
            assert measurements==0, 'This local oracle accepts at most one HMR'
            measurements+=1;phase^=outcome&val(0);q[ids[0]]=0;b[int(args[1][1:])]=outcome
        elif op=='R':assert val(0)==0
        elif op=='BIT_STORE0':b[int(args[0][1:])]=0
        elif op=='BIT_STORE1':b[int(args[0][1:])]=1
        elif op=='BIT_INVERT':b[int(args[0][1:])]=1-b.get(int(args[0][1:]),0)
        else:raise ValueError(op)
    assert len(stack)==1
    return q,phase,b


def frame_checks():
    frames=states=0
    for n in range(1,6):
        for rank in range(1,min(n,2)+1):
            for basis in itertools.combinations(range(1,1<<n),rank):
                pivots,rows,gates=multi.quotient_frame(list(basis),n,list(range(n)))
                for j,v in enumerate(basis):
                    image=sum(scalar_linear(r,v)<<i for i,r in enumerate(rows))
                    assert image==1<<pivots[j]
                seen=set()
                for x in range(1<<n):
                    got,phase,_=scalar_lines(gates,{i:(x>>i)&1 for i in range(n)})
                    y=sum(got.get(i,0)<<i for i in range(n))
                    assert not phase and y==sum(scalar_linear(r,x)<<i for i,r in enumerate(rows))
                    seen.add(y);states+=1
                assert len(seen)==1<<n;frames+=1
    return {'frames':frames,'full_cube_state_comparisons':states}


def synthesis_checks():
    rng=random.Random(202612024);cases=assignments=0
    for n in range(4,8):
        for trial in range(8):
            domain=(1<<(1<<n))-1;cols=columns(n);wires=list(range(1,n+1))
            directions=rng.sample(range(1,1<<n),2)
            pivots,frame,_=multi.quotient_frame(directions,n,wires)
            quotient=[multi.evaluate_linear(row,cols,domain)for i,row in enumerate(frame)if i not in pivots]
            products=[]
            for _ in range(2):
                a,b=rng.sample(range(1,1<<len(quotient)),2)
                products.append(multi.evaluate_linear(a,quotient,domain)&multi.evaluate_linear(b,quotient,domain))
            rows=[1<<i for i in range(n)]
            for _ in range(3*n):
                a,b=rng.sample(range(n),2);rows[b]^=rows[a]
            const=rng.randrange(1<<n)
            v=[sum(scalar_linear(row,d)<<i for i,row in enumerate(rows))for d in directions]
            formal=[0]+[row|(((const>>i)&1)<<n)|sum(((vv>>i)&1)<<(n+1+j)for j,vv in enumerate(v))for i,row in enumerate(rows)]
            actual=[0]
            for i,row in enumerate(rows):
                value=multi.evaluate_linear(row|(((const>>i)&1)<<n),cols,domain)
                for j,vv in enumerate(v):
                    if vv>>i&1:value^=products[j]
                actual.append(value)
            chart=[0]+cols
            mapped={'status':'EXACT_VALUE_AND_PHASE_MAP','wires':wires,'formal':formal,'actual':actual,'products':products,'target':0}
            report,gates=multi.synthesize(mapped,chart,domain)
            assert report['status']=='EXACT_COMPLETE_CHART_EXTENSION'
            outputs=set()
            for x in range(1<<n):
                got,phase,_=scalar_lines(gates,{i+1:(x>>i)&1 for i in range(n)})
                expected=[(truth>>x)&1 for truth in actual]
                assert not phase and [got.get(i,0)for i in range(n+1)]==expected
                outputs.add(tuple(expected));assignments+=1
            assert len(outputs)==1<<n;cases+=1
    # A source affine part with rank n-1; the first nonlinear atom is the
    # lawful product x0*1, so completion must transfer x0 into the affine part.
    n=4;cols=columns(n);domain=(1<<(1<<n))-1
    products=[cols[0],cols[1]&cols[2]]
    formal=[0,(1<<(n+1))|(1<<(n+2))]+[1<<i for i in range(1,n)]
    actual=[0,cols[0]^(cols[1]&cols[2]),*cols[1:]]
    mapped={'status':'EXACT_VALUE_AND_PHASE_MAP','wires':list(range(1,n+1)),'formal':formal,'actual':actual,'products':products,'target':0}
    report,gates=multi.synthesize(mapped,[0]+cols,domain)
    assert report['status']=='EXACT_COMPLETE_CHART_EXTENSION' and report['affine_completion']
    for x in range(1<<n):
        got,phase,_=scalar_lines(gates,{i+1:(x>>i)&1 for i in range(n)})
        assert not phase and [got.get(i,0)for i in range(n+1)]==[(v>>x)&1 for v in actual]
        assignments+=1
    return {'generated_maps':cases,'singular_completion_cases':1,'full_cube_state_comparisons':assignments}


def classical_regression():
    lines=['HMR q0 b0','BIT_STORE1 b1 if b0']
    mapped=multi.source_map(lines,[0,2],3,0)
    assert mapped['status']=='EXACT_VALUE_AND_PHASE_MAP' and mapped['written_bits']==[0,1]
    for m in (0,1):
        _,phase,b=scalar_lines(lines,{0:0,1:1},m)
        assert phase==0 and b.get(1,0)==m
    rejected=False
    try:multi.local.dead_outputs(lines+['X q1 if b1'],0,1,set(mapped['written_bits']))
    except multi.local.Refused:rejected=True
    assert rejected
    # The suffix window can end before POP_CONDITION restores a pending bit.
    # Empty unread alone is insufficient: every removed bit must have its
    # explicit unconditional-overwrite witness inside the retained suffix.
    suffix=['HMR q0 b0','PUSH_CONDITION if b2','BIT_STORE0 b0']
    try:
        overwritten,unread=multi.local.dead_outputs(suffix,0,0,{0})
        incomplete_refused=bool(unread)or set(overwritten)!={0}
    except multi.local.Refused:incomplete_refused=True
    assert incomplete_refused
    return {'both_outcome_written_bit_union':[0,1],'live_branch_only_write_rejected':True,
            'open_suffix_scope_requires_complete_overwrite_witness':True}


def actual_window(window):
    receipt=json.loads((FRAMES/'dqi_local_context.json').read_text())
    binding=json.loads((FRAMES/'source_binding.json').read_text())
    assert sha(window)==receipt['source_window_sha256']==binding['window_sha256']
    assert sha(FRAMES/'source_binding.json')==receipt['source_binding_manifest_sha256']
    assert sha(FRAMES/'first_dqi_snapshot.json')==binding['snapshot_sha256']
    assert binding['source_sha256']==receipt['source_v6_canonical_sha256']
    raw=window.read_text().splitlines();first=receipt['source_window_first_line'];prefix=receipt['prefix_line']
    row=receipt['blocks'][0];a=row['source_start'];b=row['source_end']
    original=raw[a-first:b-first+1]
    assert hashlib.sha256(('\n'.join(original)+'\n').encode()).hexdigest()==row['source_block_sha256']
    replacement=row['replacement_gates']
    assert hashlib.sha256(('\n'.join(replacement)+'\n').encode()).hexdigest()==row['replacement_sha256']
    assert row['classical_outputs_dead'] and not row['unread_bits']
    assert set(row['unconditional_overwrites'])=={'49612'}
    incoming=receipt['arbitrary_input_bits'];support=receipt['local_support'];count=0
    before=raw[prefix-first:a-first]
    # This actual prefix is record-free in its value coordinates. Its phase
    # can be arbitrary; only the replacement's relative phase is compared.
    assert not any(line.split()[0]in {'HMR','R','PUSH_CONDITION','POP_CONDITION'}for line in before)
    for x in range(1<<len(incoming)):
        initial={q:(x>>j)&1 for j,q in enumerate(incoming)}
        entry,_,_=scalar_lines(before,initial)
        for m in (0,1):
            old,pold,_=scalar_lines(original,entry,m)
            new,pnew,_=scalar_lines(replacement,entry,m)
            assert pold==pnew==0
            assert all(old.get(q,0)==new.get(q,0)for q in support)
            count+=1
    return {'source_window_sha256':sha(window),'source_binding_sha256':sha(FRAMES/'source_binding.json'),
            'source_block_sha256':row['source_block_sha256'],'replacement_sha256':row['replacement_sha256'],
            'arbitrary_prefix_input_bits':len(incoming),'all_input_measurement_cases':count,
            'quantum_outputs_and_phase_equal':True,'classical_overwrite_witness':row['unconditional_overwrites']}


def output_failure(compiler):
    with tempfile.TemporaryDirectory()as tmp:
        source=Path(tmp)/'source.kmx'
        source.write_text('APPEND_TO_REGISTER q7 r0\nREGISTER r0 "data"\nX q7\n')
        r=subprocess.run([str(compiler),str(source),'/dev/full','--affine'],capture_output=True,text=True)
        assert r.returncode!=0 and 'output write failed'in r.stderr and not r.stdout
        return {'device':'/dev/full','returncode':r.returncode,'error':r.stderr.strip(),'no_success_report':True}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compiler',type=Path,required=True);p.add_argument('--window',type=Path,required=True)
    p.add_argument('--receipt',type=Path,required=True);a=p.parse_args()
    bound={name:sha(FRAMES/name)for name in ('lifetime_pack.cc','contextual_multi.py','capture_source_snapshot.py','probe_dqi_context.py')}
    helpers={Path(fn.__code__.co_filename)for fn in (
        multi.local.inverse,multi.local.affine_gates,multi.local.pmul,multi.local.parse,
        multi.local.reads_writes,multi.local.dead_outputs,multi.single.factor_quadratic,
        multi.single.pair_gates,multi.single.evaluate,multi.Span.add,multi.Span.solve)}
    dependencies={str(path.relative_to(HERE.parents[1])):sha(path)for path in sorted(helpers)}
    result={'status':'PASS_BOUNDED_INDEPENDENT_FRAME_REVIEW','frame_algebra':frame_checks(),
            'ambient_synthesis':synthesis_checks(),'classical_write_regression':classical_regression(),
            'actual_dqi_window':actual_window(a.window),'output_failure':output_failure(a.compiler),
            'reviewed_sources_sha256':bound,'helper_dependencies_sha256':dependencies,
            'compiler_sha256':sha(a.compiler),'review_script_sha256':sha(__file__),
            'scope':'Independent finite semantic and actual local-window checks; neither a complete DQI replay nor a performance claim.'}
    assert bound=={name:sha(FRAMES/name)for name in bound}
    assert dependencies=={str(path.relative_to(HERE.parents[1])):sha(path)for path in sorted(helpers)}
    a.receipt.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
