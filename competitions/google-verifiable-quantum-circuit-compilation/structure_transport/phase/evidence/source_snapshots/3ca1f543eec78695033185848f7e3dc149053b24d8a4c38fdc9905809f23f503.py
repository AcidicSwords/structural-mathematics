"""Emit one source-bound temporal proposal and run the full exact certificate.

Failed candidates and their concrete counterexamples are retained. Sampling
is never accepted as a certificate.
"""
from __future__ import annotations
import argparse
import hashlib
import io
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'quantum-research'))
import certify_invsqrt


def emit(circuit_path, proposal_path, number, output_prefix):
    import kickmix as km
    raw = circuit_path.read_bytes()
    c = km.Circuit.from_file(io.BytesIO(raw))
    lines = str(c).splitlines()
    proposals = json.loads(proposal_path.read_text())
    if hashlib.sha256(raw).hexdigest() != proposals['circuit_sha256']:
        raise ValueError('circuit/proposal binding mismatch')
    hit = proposals['hits'][number]
    start, end, later = hit['start_index'], hit['end_index'], hit['replacement_cut']
    if hashlib.sha256('\n'.join(lines[start:end + 1]).encode()).hexdigest() != hit['source_block_sha256']:
        raise ValueError('source-block mismatch')
    if later <= end:
        raise ValueError('replacement precedes availability')
    new_bit = c.num_bits
    save = hit['replacement_guarded'] or hit['add_guarded_NEG']
    output = []
    for i, line in enumerate(lines):
        if i == start and save:
            output += [f'BIT_STORE0 b{new_bit}', f'BIT_INVERT b{new_bit} if b{hit["condition_bit"]}']
        if i == later:
            op = 'Z' if len(hit['replacement_qubits']) == 1 else 'CZ'
            gate = op + ' ' + ' '.join(f'q{q}' for q in hit['replacement_qubits'])
            if hit['replacement_guarded']:
                gate += f' if b{new_bit}'
            output.append(gate)
            if hit['add_guarded_NEG']:
                output.append(f'NEG if b{new_bit}')
        if not start <= i <= end:
            output.append(line)
    emitted = km.Circuit('\n'.join(output) + '\n')
    output_prefix.parent.mkdir(parents=True, exist_ok=True)
    kmx = output_prefix.with_suffix('.kmx')
    kmb = output_prefix.with_suffix('.kmb')
    kmx.write_text(str(emitted))
    emitted.to_file(kmb, format='kmb')
    report = {'source_circuit_sha256': proposals['circuit_sha256'],
              'proposal_file_sha256': hashlib.sha256(proposal_path.read_bytes()).hexdigest(),
              'proposal': hit, 'candidate_sha256': hashlib.sha256(kmb.read_bytes()).hexdigest(),
              'qubits_before': c.num_qubits, 'qubits_after': emitted.num_qubits,
              'classical_bits_before': c.num_bits, 'classical_bits_after': emitted.num_bits,
              'static_toffoli_like_removed_proposed': hit['static_toffoli_like_removed']}
    started = time.perf_counter()
    try:
        report['certificate'] = certify_invsqrt.certify(kmb)
        report['status'] = 'PASS_FULL_DOMAIN_ALL_RECORDS_CANDIDATE'
    except (ValueError, RuntimeError) as error:
        report['status'] = 'REJECTED_BY_FULL_DOMAIN_CERTIFICATE'
        report['error'] = str(error)
        report['error_type'] = type(error).__name__
    report['verification_seconds'] = time.perf_counter() - started
    report['emitter_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    output_prefix.with_suffix('.json').write_text(json.dumps(report, indent=2) + '\n')
    return report


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('circuit', type=Path)
    ap.add_argument('proposals', type=Path)
    ap.add_argument('--number', type=int, required=True)
    ap.add_argument('--output-prefix', type=Path, required=True)
    args = ap.parse_args()
    r = emit(args.circuit, args.proposals, args.number, args.output_prefix)
    print(json.dumps({k: v for k, v in r.items() if k not in ('certificate', 'proposal')}, indent=2))
