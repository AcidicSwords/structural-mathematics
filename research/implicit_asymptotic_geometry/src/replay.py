"""Replay checked rate and constant certificates (no LP search)."""
import json
from fractions import Fraction as F
from pathlib import Path
from geometry import Circuit,check,need
from entropy import constant_certificate


def serialize(Q):
    return {'dimension':Q.d,'root':Q.root,'gates':[[op,str(a),list(b)] if op=='leaf' else [op,a,b] for op,a,b in Q.gates]}


def deserialize(q):
    return Circuit(q['dimension'],tuple((op,F(a),tuple(b)) if op=='leaf' else (op,a,b) for op,a,b in q['gates']),q['root'])


def plain(obj):
    if isinstance(obj,F):return str(obj)
    if isinstance(obj,(tuple,list)):return [plain(x) for x in obj]
    if isinstance(obj,dict):return {k:plain(v) for k,v in obj.items()}
    return obj


def replay(records):
    for r in records:
        Q=deserialize(r['source']);alpha=r['alpha']
        if r['type']=='rate':out=plain(check(Q,alpha,r['certificate']))
        elif r['type']=='constant':
            e=r['certificate'];out=plain(constant_certificate(Q,alpha,e['delta'],e['masses'],e['edges'],e['u'],e['bits']))
        else:raise ValueError('unknown certificate type')
        need(out==r['expected'],'replay disagrees: '+r['name'])
    return len(records)


if __name__=='__main__':
    path=Path(__file__).resolve().parents[1]/'evidence'/'certificates.json'
    print('PASS',replay(json.loads(path.read_text())),'source-specific exact certificates')
