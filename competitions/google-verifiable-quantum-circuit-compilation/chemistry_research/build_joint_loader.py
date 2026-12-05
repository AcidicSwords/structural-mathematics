"""Build full-XOR loaders from the actual recovered source table, not NPZ words.

Uses the pinned host runtime and existing repository all-target checker.
Writes a new component only after all windows pass the symbolic check.
Native organizer pricing is a separate step; do not label this a scored ZIP.
"""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from joint_banked import plan, emit


def build(source, destination, splits=(16,32,64), receiver_fiber=False):
    import kickmix
    from projective_loader import read_source
    from check_total_xor import prove
    from native_product_rank import pack

    if destination.exists():
        raise FileExistsError(destination)
    params, programs, words = read_source(source)
    if words.shape[1] != 75 or len(programs) != 15:
        raise ValueError('expected five-word, fifteen-window source')
    addresses = np.arange(len(words))
    previous = np.zeros((len(words),5),dtype=int)
    receipts=[]
    with TemporaryDirectory(dir=destination.resolve().parent) as tmp:
        out=Path(tmp)
        for k,raw in enumerate(programs):
            header=[line for line in raw.decode().splitlines()
                    if line.startswith(('REGISTER ','APPEND_TO_REGISTER '))]
            current=words[:,5*k:5*k+5]
            delta=current^previous; previous=current
            table=[sum(int(v)<<(7*j) for j,v in enumerate(row)) for row in delta]
            expected=[pack((delta[:,j//7]>>(j%7))&1) for j in range(35)]
            candidates=[]
            for columns in splits:
                p=plan(table,35,columns,receiver_fiber=receiver_fiber)
                try:
                    ops,r=emit(p,range(11),range(11,46),range(46,128))
                except ValueError as e:
                    if str(e)!='workspace cap exceeded': raise
                    continue
                candidates.append((r['paid_CCX'],len(ops),columns,ops,r,p.independent_products))
            if not candidates:
                raise ValueError('no split fits the ANGLE cap')
            _,_,columns,ops,r,independent=min(candidates,key=lambda c:c[:3])
            code='\n'.join(header+ops)+'\n'
            if not prove(code.encode(),addresses,expected):
                raise ValueError(f'full-XOR certificate failed for batch {k}')
            circuit=kickmix.Circuit(code)
            path=out/f'angle_k_{k}.kmb'
            circuit.to_file(str(path),'kmb')
            # Reparse emitted bytes and verify the actual serialized candidate.
            import io
            replay=kickmix.Circuit.from_file(str(path)); stream=io.BytesIO()
            replay.to_file(stream,format='kmx')
            if not prove(stream.getvalue(),addresses,expected):
                raise ValueError(f'KMB replay failed for batch {k}')
            native=int(replay.operation_statistics().num_toffoli_like)
            if native!=r['paid_CCX']:
                raise ValueError('native static paid count differs from emitter')
            receipts.append(dict(batch=k,columns=columns,independent_mixed=independent,
                                 **r,kmb_sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
        params['angle_words']=words
        np.savez(out/'submission.npz',**params)
        report=dict(status='FULL_XOR_CERTIFIED_UNPRICED',receiver_fiber=receiver_fiber,
                    source_sha256=hashlib.file_digest(source.open('rb'),'sha256').hexdigest(),
                    addresses=len(words),windows=receipts,
                    static_paid_per_pass=sum(r['paid_CCX'] for r in receipts))
        (out/'joint_loader_receipt.json').write_text(json.dumps(report,indent=2)+'\n')
        destination.mkdir()
        for path in out.iterdir(): path.rename(destination/path.name)
    return report

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path); p.add_argument('destination',type=Path)
    p.add_argument('--receiver-fiber',action='store_true')
    a=p.parse_args(); print(json.dumps(build(a.source.resolve(),a.destination.resolve(),receiver_fiber=a.receiver_fiber),indent=2))
