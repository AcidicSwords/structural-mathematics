"""Apply complete-history quotient synthesis to the actual first DQI peaks."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re

import contextual_multi as multi
from contextual_multi import local

FIRST=97660000
PREFIX=97664350
INPUTS=[214,150,50,302,749,636,571,717,650,600,262,854]
BLOCKS=[(97664688,97664886),(97664887,97665388),(97665389,97665970)]
KMX_SHA='4f5499a873ca89704f6c37b2016ef8786f739e3d9bc04a13f61a27b56c0e0e85'


def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--window',type=Path,required=True)
    p.add_argument('--snapshot',type=Path,required=True)
    p.add_argument('--binding',type=Path,required=True)
    p.add_argument('--receipt',type=Path,required=True)
    p.add_argument('--work',type=Path,required=True)
    args=p.parse_args();raw=args.window.read_text().splitlines();snapshot=json.loads(args.snapshot.read_text())
    binding=json.loads(args.binding.read_text())
    assert binding['status']=='SOURCE_BOUND_CONSERVATIVE_SNAPSHOT_AND_LITERAL_WINDOW'
    assert binding['source_sha256']==KMX_SHA
    assert binding['snapshot_sha256']==sha(args.snapshot) and binding['snapshot_line']==PREFIX
    assert binding['window_sha256']==sha(args.window)
    assert (binding['window_first_line'],binding['window_last_line'])==(FIRST,FIRST+15000)
    assert len(raw)==15001 and snapshot['snapshot_line']==PREFIX and snapshot['affine_enabled']
    support=sorted({int(t[1:])for line in raw[PREFIX-FIRST:BLOCKS[-1][1]-FIRST+1]
                    for t in line.split()if t.startswith('q')})
    assert set(support)&set(snapshot['snapshot_live'])==set(INPUTS)
    labels={q:i for i,q in enumerate(support)}
    reduced=[re.sub(r'\bq(\d+)\b',lambda m:'q'+str(labels[int(m[1])]),line)
             for line in raw[PREFIX-FIRST:BLOCKS[-1][1]-FIRST+1]]
    domain=(1<<4096)-1;columns=[0]*len(support)
    for j,q in enumerate(INPUTS):columns[labels[q]]=sum(1<<v for v in range(4096)if v>>j&1)
    charts={};cuts={a-PREFIX for a,b in BLOCKS}
    for index,line in enumerate(reduced):
        if index in cuts:charts[index]=columns.copy()
        op,t,guard=local.parse(line)
        q=[int(x[1:])for x in t if x.startswith('q')]
        if op in {'X','CX','CCX','SWAP','R','HMR'} and guard is not None:
            raise ValueError('Record-dependent quantum coordinates in source prefix')
        if op=='X':columns[q[0]]^=domain
        elif op=='CX':columns[q[1]]^=columns[q[0]]
        elif op=='CCX':columns[q[2]]^=columns[q[0]]&columns[q[1]]
        elif op=='SWAP':columns[q[0]],columns[q[1]]=columns[q[1]],columns[q[0]]
        elif op=='HMR':columns[q[0]]=0
        elif op=='R':assert columns[q[0]]==0
        elif op not in {'Z','CZ','CCZ','NEG','BIT_INVERT','BIT_STORE0','BIT_STORE1'}:
            raise ValueError(op)
    records=[];args.work.mkdir(parents=True,exist_ok=True)
    for start,end in BLOCKS:
        a,b=start-PREFIX,end-PREFIX
        target=int(local.parse(reduced[a])[1][-1][1:])
        mapped=multi.source_map(reduced[a:b+1],charts[a],domain,target)
        result,gates=multi.synthesize(mapped,charts[a],domain)
        alternatives=[]
        if result['status']=='NO_QUADRATIC_ON_COMMON_QUOTIENT' and result.get('affine_completion'):
            for choice in range(1,len(support)-1):
                proposal,emitted=multi.synthesize(mapped,charts[a],domain,completion_choice=choice)
                alternatives.append(proposal)
                if emitted is not None:
                    result,gates=proposal,emitted;break
        row={'source_start':start,'source_end':end,'source_block_sha256':hashlib.sha256(
              ('\n'.join(raw[start-FIRST:end-FIRST+1])+'\n').encode()).hexdigest(),
             'source_target':support[target],'map_status':mapped['status'],'extension':result,
             'other_affine_completions':alternatives}
        if 'written_bits'in mapped:
            try:
                overwritten,unread=local.dead_outputs(raw,start-FIRST,end-FIRST,set(mapped['written_bits']))
                if unread or set(overwritten)!=set(mapped['written_bits']):
                    raise local.Refused('Truncated suffix cannot establish global deadness without an unconditional overwrite')
                row.update(classical_outputs_dead=True,unconditional_overwrites={str(k):FIRST+v for k,v in overwritten.items()},
                           unread_bits=unread)
            except local.Refused as exc:row.update(classical_outputs_dead=False,classical_refusal=str(exc))
        if gates is not None:
            physical=[re.sub(r'\bq(\d+)\b',lambda m:'q'+str(support[int(m[1])]),line)for line in gates]
            output=args.work/f'candidate_{start}_{end}.kmx';output.write_text('\n'.join(physical)+'\n')
            row.update(replacement_file=str(output),replacement_sha256=sha(output),replacement_gates=physical)
        records.append(row)
    report={'status':'LOCAL_HISTORY_QUOTIENT_RESULTS_NOT_A_COMPLETE_DQI_GAIN',
            'source_v6_canonical_sha256':KMX_SHA,'source_window_sha256':sha(args.window),
            'source_window_first_line':FIRST,'source_window_last_line':FIRST+len(raw)-1,
            'known_zero_snapshot_sha256':sha(args.snapshot),'prefix_line':PREFIX,
            'source_binding_manifest_sha256':sha(args.binding),
            'snapshot_live_total':len(snapshot['snapshot_live']),'local_support':support,'arbitrary_input_bits':INPUTS,
            'known_zero_other_local_wires':sorted(set(support)-set(INPUTS)),
            'complete_prefix_assignments':4096,'prefix_sha256':hashlib.sha256(
                ('\n'.join(raw[PREFIX-FIRST:BLOCKS[0][0]-FIRST])+'\n').encode()).hexdigest(),
            'script_sha256':sha(__file__),'synthesis_sha256':sha(multi.__file__),'blocks':records,
            'scope':'Complete12-bit source-prefix charts and both local measurement phases. A local replacement additionally requires dead classical outputs. No complete900-qubit width reduction or score improvement follows from these local results.'}
    args.receipt.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps([{'start':r['source_start'],'map':r['map_status'],'result':r['extension']['status'],
                       'paid_before':r['extension'].get('paid_before'),'paid_after':r['extension'].get('paid_after'),
                       'classical_dead':r.get('classical_outputs_dead')}for r in records]))


if __name__=='__main__':main()
