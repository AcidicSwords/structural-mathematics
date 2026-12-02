"""Verify the contextual 32/62T serialized artifacts and their norm-zero law."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import phase32
import phase33
from verify_phase33 import check, expected_phase, inverse, phase_truth, records

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream-root', type=Path, default=phase33.DEFAULT_UPSTREAM)
    args = parser.parse_args()
    modules = phase33.load_upstream(args.upstream_root)
    inv = [inverse(x) for x in range(4096)]
    baseline_path = HERE / 'evidence/verification.json'
    baseline_raw = baseline_path.read_bytes()
    baseline = json.loads(baseline_raw)
    assert baseline['status'] == 'PASS_EXACT_33_63_PHASE_ADAPTERS'
    report = {'status': 'PASS_EXACT_CONTEXTUAL_32_62_PHASE', 'formula': phase32.formula(modules),
        'cases': {}, 'public_baseline_receipt_sha256': hashlib.sha256(baseline_raw).hexdigest(),
        'upstream_commit': phase33.UPSTREAM_COMMIT}
    for label, options in [('phase32', {}), ('phase32_zero', {'zero': True}), ('phase62_quantum', {'quantum': True})]:
        circuit = phase32.build(modules=modules, **options)
        path = HERE / 'evidence' / f'{label}.kmx'
        assert path.read_text() == str(circuit)
        result = check(circuit, expected_phase(inv, **options), quantum=options.get('quantum', False))
        assert result['toffoli_like'] == (62 if options.get('quantum') else 32)
        report['cases'][label] = result
        print(label, result['toffoli_like'], result['input_count'], result['symbolic_fresh_hmr_variables'], flush=True)
    report['coefficient_basis'] = []
    for mask in [0] + [1 << j for j in range(12)]:
        for zero in (False, True):
            circuit = phase32.build(mask=mask, zero=zero, modules=modules)
            result = check(circuit, expected_phase(inv, mask=mask, zero=zero))
            report['coefficient_basis'].append({'mask': mask, 'zero_phase': zero,
                'sha256': result['circuit_sha256'], 'input_count': result['input_count'],
                'all_records': True, 'toffoli_like': result['toffoli_like']})

    # Independently exhaust the norm nondegeneracy in the exact tower in use.
    _, old, public = modules
    to, frm, K = old.tower(12)
    f = old.field(6)
    def apply(columns, value):
        out = 0
        for i, col in enumerate(columns):
            if value >> i & 1: out ^= col
        return out
    norm_zeros = []
    for x in range(4096):
        transformed = apply(to, x); a, b = transformed & 63, transformed >> 6
        norm = f.mul(a,a) ^ f.mul(a,b) ^ f.mul(K, f.mul(b,b))
        if norm == 0: norm_zeros.append(x)
    assert norm_zeros == [0]
    report['norm_lemma'] = {'all_inputs': 4096, 'zero_preimage': norm_zeros,
        'tower12_TO_columns': to, 'tower12_FROM_columns': frm, 'tower12_K': K,
        'gf64_modulus': f.modulus, 'formula': 'N(a+b*t)=a^2+a*b+K*b^2'}

    # The change at D=0 is real; the scalar inverse output is not preserved.
    # Evaluate the public GF64 DAG independently at all 64 input values.
    dag = public.W14_JOINT18
    def affine(mask, values):
        out = mask & 1
        for i, value in enumerate(values):
            if mask >> (1+i) & 1: out ^= value
        return out
    scalar_checks = []
    for D in range(64):
        t = apply(public.TO6, D)
        bits = [(t >> j) & 1 for j in range(6)]
        raw = [affine(left, bits) & affine(right, bits) for left,right in dag['raw_gates']]
        prefix = bits + raw
        forms = old.ref.norm_forms(dag['K'])
        n3 = sum(affine(form, prefix) << j for j,form in enumerate(forms))
        f3 = old.field(3); i3 = f3.invert(n3) if n3 else 0
        source = prefix + [(i3 >> j) & 1 for j in range(3)]
        products = [affine(left, source) & affine(right, source) for left,right in dag['gates']]
        full = source + products
        value = sum(affine(e,full) << j for j,e in enumerate(dag['outputs'][:6]))
        flag = affine(dag['outputs'][6], full)
        assert flag == (D == 0)
        modified = phase32.contextual_modules(modules)[2].W14_JOINT18['outputs'][:6]
        variant = sum(affine(e,full) << j for j,e in enumerate(modified))
        scalar, changed = apply(public.FROM6, value), apply(public.FROM6, variant)
        expected = f.invert(D) if D else 0
        assert scalar == expected
        assert changed == expected ^ (53 if D == 0 else 0)
        scalar_checks.append(changed)
    report['modified_scalar_lemma'] = {'all_inputs': 64, 'error_only_at': [0], 'zero_output': scalar_checks[0],
        'all_outputs_sha256': hashlib.sha256(bytes(scalar_checks)).hexdigest()}
    c = phase32.build(modules=modules)
    wrong = str(c) + '\nZ q0\n'
    report['negative_control'] = {'fault': 'append Z q0',
        'deterministic_phase_rejected': phase_truth(wrong,c.num_qubits,c.num_bits,12) != expected_phase(inv)}
    assert report['negative_control']['deterministic_phase_rejected']
    report['source_files_sha256'] = phase33.source_hashes(modules[0])
    report['own_sources_sha256'] = {name: hashlib.sha256((HERE/name).read_bytes()).hexdigest()
        for name in ('phase32.py','phase33.py','verify_phase32.py','verify_phase33.py')}
    report['checker_sha256'] = hashlib.sha256(records.SOURCE_BYTES).hexdigest()
    report['checker_helper_sha256'] = hashlib.sha256(records.BASE_BYTES).hexdigest()
    report['same_interface_comparison'] = {
        'classical': {'public_toffoli': 34, 'candidate_toffoli': 32, 'qubits_both': 33, 'relative_reduction': '1/17'},
        'quantum': {'public_toffoli': 64, 'candidate_toffoli': 62, 'qubits_both': 45, 'relative_reduction': '1/32'}}
    report['not_claimed'] = ['scalar inversion output preserved at zero', 'optimality', 'official verifier acceptance',
        'current 900Q decoder resource reduction', 'public leaderboard improvement']
    assert baseline_path.read_bytes() == baseline_raw
    (HERE/'evidence/verification32.json').write_text(json.dumps(report, indent=2)+'\n')
    print(report['status'])


if __name__ == '__main__':
    main()
