"""32T/62T inverse phase by quotienting out the norm-zero output direction.

The public 18-AND inverse DAG has zero indicator F=g0+1555(prefix).
Replacing g0 by 1555 changes its six outputs only by v*[D=0].
In the outer field inversion, x multiplies every output, and
Norm(x)=0 iff x=0. Thus this direction is unobservable by the receptor.
Cleanup must use the modified outputs; retaining the original cleanup would
be wrong. Optional [x=0] phase is evaluated separately with classical control.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace

import phase33 as parent

HERE = Path(__file__).resolve().parent


def contextual_modules(modules):
    root, old, public = modules
    original = public.W14_JOINT18
    assert original['outputs'][6] == ((1 << 16) ^ 1555)
    dag = dict(original)
    dag['outputs'] = [((e & ~(1 << 16)) ^ (1555 if e & (1 << 16) else 0)) for e in original['outputs'][:6]]
    dag['outputs'].append(original['outputs'][6])
    variant = SimpleNamespace(W14_JOINT18=dag, TO6=public.TO6, FROM6=public.FROM6)
    return root, old, variant


def phase_inverse12(b, x, L, zero_mask=None, *, modules=None):
    """Exact full-field phase, 32T for classical L /62T for quantum L."""
    modules = modules or parent.load_upstream()
    return parent.phase_inverse12(b, x, L, zero_mask, modules=contextual_modules(modules))


def build(*, mask=1, zero=False, quantum=False, modules=None):
    modules = modules or parent.load_upstream()
    return parent.build(mask=mask, zero=zero, quantum=quantum, modules=contextual_modules(modules))


def formula(modules):
    _, old, public = modules
    vector = sum(((e >> 16) & 1) << j for j, e in enumerate(public.W14_JOINT18['outputs'][:6]))
    polynomial_vector = 0
    for j, column in enumerate(public.FROM6):
        if (vector >> j) & 1:
            polynomial_vector ^= column
    return {'omitted_gate_index': 0, 'omitted_gate_affine_controls': public.W14_JOINT18['gates'][0],
        'zero_indicator_expression': {'affine_prefix_mask': 1555, 'gate_mask': 1 << 16},
        'tower_output_error_vector': vector, 'polynomial_output_error_vector': polynomial_vector,
        'TO6_columns': public.TO6, 'FROM6_columns': public.FROM6,
        'identity': 'out_modified(D) = inv0(D) XOR polynomial_output_error_vector * [D=0]',
        'observer_identity': 'x * [Norm_GF4096_GF64(x)=0] = 0, including x=0',
        'cleanup': 'measurement outputs are repaid against modified output expressions'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream-root', type=Path, default=parent.DEFAULT_UPSTREAM)
    parser.add_argument('--output-dir', type=Path, default=HERE / 'evidence')
    args = parser.parse_args()
    modules = parent.load_upstream(args.upstream_root)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    report = {'upstream_commit': parent.UPSTREAM_COMMIT, 'formula': formula(modules), 'circuits': {}}
    for label, options in [('phase32', {}), ('phase32_zero', {'zero': True}), ('phase62_quantum', {'quantum': True})]:
        circuit = build(modules=modules, **options)
        text = str(circuit)
        (args.output_dir / f'{label}.kmx').write_text(text)
        stats = circuit.operation_statistics()
        report['circuits'][label] = {'sha256': hashlib.sha256(text.encode()).hexdigest(),
            'qubits': circuit.num_qubits, 'bits': circuit.num_bits, 'toffoli_like': stats.num_toffoli_like,
            'instructions': stats.num_instructions}
    report['source_files_sha256'] = parent.source_hashes(modules[0])
    report['adapter_source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['parent_adapter_sha256'] = hashlib.sha256(Path(parent.__file__).read_bytes()).hexdigest()
    (args.output_dir / 'generation32.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'formula': report['formula'], 'circuits': report['circuits']}, indent=2))


if __name__ == '__main__':
    main()
