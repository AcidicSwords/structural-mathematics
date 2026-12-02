"""Exact local certificates for actual guarded compute/phase/uncompute blocks.

Finite truth tables enumerate every admitted boundary bitstring and fresh HMR
outcome, packed into Python integers. This is a conservative partial verifier:
it refuses live classical outputs, external classical inputs and non-sign phases.
It is independent of Kickmix simulation and does not trust supplied summaries.
"""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

DATA={'X','CX','CCX','SWAP','CSWAP','HMR','R'}
META={'REGISTER','APPEND_TO_REGISTER','INFO_TAG'}

class Refused(ValueError): pass

def parse(line):
    parts=line.split()
    if not parts: return '',[],None
    if parts[0] in META: return parts[0],parts[1:],None
    cond=None
    if 'if' in parts:
        index=parts.index('if')
        if index!=len(parts)-2: raise Refused('malformed conditional instruction')
        cond=int(parts[-1][1:]);parts=parts[:index]
    return parts[0],parts[1:],cond

def reads_writes(line):
    op,args,cond=parse(line);reads=set() if cond is None else {cond};writes=set()
    if op=='HMR':writes.add(int(args[1][1:]))
    elif op in {'BIT_STORE0','BIT_STORE1'}:writes.add(int(args[0][1:]))
    elif op=='BIT_INVERT':
        bit=int(args[0][1:]);reads.add(bit);writes.add(bit)
    return reads,writes

def blocks(lines):
    stack=[];result=[]
    for index,line in enumerate(lines):
        op,_,cond=parse(line)
        if op=='PUSH_CONDITION':
            if cond is None:raise Refused('missing push condition')
            stack.append((index,cond))
        elif op=='POP_CONDITION':
            if not stack:raise Refused('unbalanced pop')
            start,guard=stack.pop()
            if not stack and any(parse(l)[0] in DATA for l in lines[start+1:index]):
                result.append((start,index,guard))
    if stack:raise Refused('unbalanced push')
    return result

def classical_boundary(lines,start,end):
    defined=set();external=set();written=set()
    scopes=[]
    for line in lines[start+1:end]:
        op,args,cond=parse(line)
        if op=='POP_CONDITION':
            if not scopes:raise Refused('unbalanced scope in classical analysis')
            defined &= scopes.pop()
            continue
        reads,writes=reads_writes(line)
        external |= reads-defined
        written|=writes
        if op=='PUSH_CONDITION':scopes.append(set(defined))
        elif cond is None:defined|=writes
    pending=set(written);overwritten={};scopes=[]
    for i in range(end+1,len(lines)):
        op,args,cond=parse(lines[i]);reads,writes=reads_writes(lines[i])
        if op=='POP_CONDITION':
            if not scopes:raise Refused('unbalanced suffix scope')
            pending |= scopes.pop()
            continue
        if pending & reads:
            raise Refused(f'live classical output(s) {sorted(pending&reads)} at line {i+1}')
        if op=='PUSH_CONDITION':scopes.append(set(pending))
        elif cond is None:
            if not scopes:
                for bit in pending&writes:overwritten[bit]=i
            pending-=writes
        if not pending and not scopes:break
    # Never-read values at end of circuit are dead as well.
    return external,written,overwritten,pending

def truth_column(index,count):
    n=1<<count;full=(1<<n)-1;stride=1<<index
    return (full//((1<<(2*stride))-1))*(((1<<stride)-1)<<stride)

def repeated(pattern,width,total):
    return pattern*(((1<<total)-1)//((1<<width)-1))

def certify_macro(lines,start,end,assumed_zero_qubits=(),assumed_one_qubits=(),max_variables=24,
                  allowed_input_patterns=None):
    op,_,guard=parse(lines[start]);assert op=='PUSH_CONDITION'
    body=lines[start+1:end]
    qs=sorted({int(x) for line in body for x in re.findall(r'\bq(\d+)\b',line)})
    zeros=set(assumed_zero_qubits)&set(qs);ones=set(assumed_one_qubits)&set(qs)
    if zeros&ones:raise Refused('inconsistent constant hypotheses')
    external,written,kills,dead_at_end=classical_boundary(lines,start,end)
    if external:raise Refused(f'external classical inputs {sorted(external)}')
    variable=[q for q in qs if q not in zeros|ones]
    width=1<<len(variable)
    if allowed_input_patterns is None:
        allowed_truth=(1<<width)-1
        allowed_patterns=None
    else:
        allowed_patterns=sorted(set(allowed_input_patterns));allowed_truth=0
        if not allowed_patterns:raise Refused('empty reachable boundary domain')
        for pattern in allowed_patterns:
            if type(pattern) is not int or not 0<=pattern<(1<<len(qs)):
                raise Refused('invalid reachable pattern')
            if any((pattern>>qs.index(q))&1 for q in zeros) or any(not ((pattern>>qs.index(q))&1) for q in ones):
                raise Refused('reachable pattern violates a constant hypothesis')
            reduced=sum(((pattern>>qs.index(q))&1)<<j for j,q in enumerate(variable))
            allowed_truth|=1<<reduced
    hmr_count=sum(parse(line)[0] in {'HMR','R'} for line in body)
    count=len(variable)+hmr_count
    if count>max_variables:raise Refused(f'{count} truth-table variables exceeds limit')
    total=1<<count;full=(1<<total)-1
    admitted=repeated(allowed_truth,width,total)
    qubits={q:0 if q in zeros else full if q in ones else truth_column(variable.index(q),count) for q in qs}
    original=qubits.copy();cbits={};stack=[full];outcome=len(variable)
    denominators=[Fraction(parse(l)[1][1]).denominator for l in body if parse(l)[0]=='Z_POW']
    denom=max(denominators,default=1)
    if denom&(denom-1):raise Refused('non-dyadic phase')
    if denom>256:raise Refused('local phase precision limit')
    bit_count=denom.bit_length();phase=[0]*bit_count
    def add_phase(mask,amount):
        amount%=2*denom
        for bit in range(bit_count):
            if not amount>>bit&1:continue
            carry=mask
            for j in range(bit,bit_count):
                old=phase[j];phase[j]^=carry;carry&=old
    for line in body:
        op,args,cond=parse(line)
        if op in META:continue
        active=stack[-1]
        if cond is not None:
            if cond not in cbits:raise Refused(f'undefined classical read b{cond}')
            active&=cbits[cond]
        if op=='PUSH_CONDITION':stack.append(active);continue
        if op=='POP_CONDITION':
            if len(stack)==1:raise Refused('unbalanced local pop')
            stack.pop();continue
        q=[int(x[1:]) for x in args if x.startswith('q')]
        if op=='X':qubits[q[0]]^=active
        elif op=='CX':qubits[q[1]]^=active&qubits[q[0]]
        elif op=='CCX':qubits[q[2]]^=active&qubits[q[0]]&qubits[q[1]]
        elif op in {'SWAP','CSWAP'}:
            if op=='CSWAP':active&=qubits[q.pop(0)]
            changed=active&(qubits[q[0]]^qubits[q[1]])
            qubits[q[0]]^=changed;qubits[q[1]]^=changed
        elif op in {'HMR','R'}:
            fresh=truth_column(outcome,count);outcome+=1
            add_phase(active&qubits[q[0]]&fresh,denom)
            qubits[q[0]]&=full^active
            if op=='HMR':
                b=int(args[1][1:]);cbits[b]=(cbits.get(b,0)&(full^active))|(fresh&active)
        elif op in {'Z','CZ','CCZ','NEG','Z_POW'}:
            mask=active
            for wire in q:mask&=qubits[wire]
            coeff=Fraction(args[1])*denom if op=='Z_POW' else denom
            if int(coeff)!=coeff:raise Refused('phase denominator mismatch')
            add_phase(mask,int(coeff))
        elif op in {'BIT_STORE0','BIT_STORE1','BIT_INVERT'}:
            b=int(args[0][1:]);old=cbits.get(b,0)
            if op=='BIT_INVERT':
                if b not in cbits:raise Refused('undefined invert')
                cbits[b]=old^active
            elif op=='BIT_STORE0':cbits[b]=old&(full^active)
            else:cbits[b]=old|active
        else:raise Refused(f'unsupported local opcode {op}')
    if len(stack)!=1:raise Refused('unbalanced local pushes')
    changed=[q for q in qs if (qubits[q]^original[q])&admitted]
    if changed:raise Refused(f'quantum boundary not restored: {changed}')
    if any(p&admitted for p in phase[:-1]):raise Refused('fractional phase remains')
    sign=phase[-1];truth=sign&allowed_truth
    if (sign^repeated(truth,width,total))&admitted:raise Refused('phase depends on an inner measurement outcome')
    # Mobius transform from Boolean truth table to algebraic normal form.
    anf=[(truth>>x)&1 for x in range(width)]
    for bit in range(len(variable)):
        for x in range(width):
            if x&(1<<bit):anf[x]^=anf[x^(1<<bit)]
    terms=[]
    for x,value in enumerate(anf):
        if value:
            terms.append(sum(1<<qs.index(variable[bit]) for bit in range(len(variable)) if x>>bit&1))
    return {'status':'PASS_EXACT_LOCAL_MACRO','start_index':start,'end_index':end,'condition_bit':guard,
            'block_sha256':hashlib.sha256('\n'.join(lines[start:end+1]).encode()).hexdigest(),
            'local_qubits':qs,'assumed_zero_qubits':sorted(zeros),'assumed_one_qubits':sorted(ones),
            'phase_ANF':terms,'fresh_outcomes':hmr_count,'variable_input_qubits':len(variable),
            'assignments_checked':total,'written_cbits':sorted(written),
            'unconditional_overwrite_indices':kills,'unread_until_circuit_end':sorted(dead_at_end),
            'reachable_input_count':None if allowed_patterns is None else len(allowed_patterns),
            'reachable_patterns_sha256':None if allowed_patterns is None else hashlib.sha256(json.dumps(allowed_patterns).encode()).hexdigest()}

def certify_block(source_lines,start_index,known_zero_set,known_one_set=(),allowed_input_patterns=None):
    for start,end,guard in blocks(source_lines):
        if start==start_index:
            return certify_macro(source_lines,start,end,known_zero_set,known_one_set,
                                 allowed_input_patterns=allowed_input_patterns)
    raise Refused('requested index is not a top-level guarded data block')

def scan(path):
    lines=path.read_text().splitlines();bs={s:(e,g) for s,e,g in blocks(lines)}
    known={};reports=[];i=0
    while i<len(lines):
        if i in bs:
            end,guard=bs[i]
            try:rec=certify_macro(lines,i,end,[q for q,v in known.items() if v==0],[q for q,v in known.items() if v==1])
            except Refused as e:rec={'status':'REFUSED','start_index':i,'end_index':end,'reason':str(e)}
            reports.append(rec);i=end+1;continue
        op,args,cond=parse(lines[i]);q=[int(x[1:]) for x in args if x.startswith('q')]
        if op=='APPEND_TO_REGISTER':known[int(args[0][1:])]=None
        # Unallocated/never-touched scratch is initially zero.
        for wire in q:known.setdefault(wire,0)
        if op in {'HMR','R'}:known[q[0]]=0
        elif op=='X':known[q[0]]=None if known[q[0]] is None else 1-known[q[0]]
        elif op in {'CX','CCX'}:
            ctrls=[known[x] for x in q[:-1]]
            if 0 not in ctrls:known[q[-1]]=None if None in ctrls or known[q[-1]] is None else 1-known[q[-1]]
        elif op=='SWAP':known[q[0]],known[q[1]]=known[q[1]],known[q[0]]
        elif op=='CSWAP':
            if known[q[0]]==1:known[q[1]],known[q[2]]=known[q[2]],known[q[1]]
            elif known[q[0]] is None:known[q[1]]=known[q[2]]=None
        i+=1
    # Scan hypotheses are exploratory until every preceding macro is certified;
    # the global checker must recheck each constant against its exact state.
    return {'status':'LOCAL_CANDIDATE_CERTIFICATES','circuit_text_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
            'summary':dict(Counter(r['status'] for r in reports)),'macros':reports,
            'scope':'Each PASS is conditional on the listed zero/one entry hypotheses. No whole-circuit conclusion without global checking of those hypotheses.'}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('circuit',type=Path);p.add_argument('--output',type=Path,required=True);args=p.parse_args()
    report=scan(args.circuit);args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'summary':report['summary'],'refused':[(r['start_index']+1,r['reason']) for r in report['macros'] if r['status']=='REFUSED']},indent=2))
