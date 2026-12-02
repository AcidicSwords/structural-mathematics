"""Receptor-preserving adapter: a 33T GF(4096) inverse phase.

The 18-AND GF64 DAG is existing Apache-2.0 public work in Acceleratorer,
commit 884620713e9a074503f90b4435500b4d941f7817, pro_jet.py.  This adapter
replaces the 19-AND scalar stage of its older phase34/quantum64 component;
it retains the nonlinear prefix until every measurement sign is repaid.
It changes no upstream module.  The caller supplies classical or quantum L.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

import kickmix as km

HERE = Path(__file__).resolve().parent
DEFAULT_UPSTREAM = Path('/workspace/scratch/281fe25db30b/quantum-sota-research/inspection/acceleratorer/src/dqi/pro_q2_897')
UPSTREAM_COMMIT = '884620713e9a074503f90b4435500b4d941f7817'


def load_upstream(root=DEFAULT_UPSTREAM):
    root = Path(root).resolve()
    binding = json.loads((HERE / 'upstream_binding.json').read_text())
    if binding['upstream_commit'] != UPSTREAM_COMMIT:
        raise RuntimeError('source binding commit mismatch')
    for name, expected in binding['source_files_sha256'].items():
        path = root / name
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise RuntimeError(f'upstream source mismatch: {name}')
    sys.path.insert(0, str(root))
    sys.modules['circ'] = km
    from exp.jet24 import kernel, pro_jet
    if any(not Path(m.__file__).resolve().is_relative_to(root) for m in (kernel, pro_jet)):
        raise RuntimeError('an incompatible upstream module was already imported')
    return root, kernel, pro_jet


def phase_inverse12(b, x, L, zero_mask=None, *, modules=None):
    """Preserve x,L and apply (-1)^(L.inv0(x) + zero_mask*[x=0]).

    33 Toffolis for a classical L, 63 for a quantum L; 21 private qubits.
    zero_mask is classical. All internal raw measurement outcomes are repaid.
    The quantum coefficient interface needs 30 additional CCZ gates.
    """
    _, old, new = modules or load_upstream()
    dag = new.W14_JOINT18
    to12, frm12, K12 = old.tower(12)
    old.linear_inplace(b, x, to12)
    transpose = [sum(((frm12[i] >> j) & 1) << i for i in range(12)) for j in range(12)]
    old.linear_inplace(b, L, transpose)

    D = b.alloc_qubits(6)
    old.norm_xor_noscratch(b, x, D, K12)
    old.linear_inplace(b, D, new.TO6)
    g = b.alloc_qubits(6)
    for i, (left, right) in enumerate(dag['raw_gates']):
        with old.ref.expose_pair(b, D, left, right) as (p, q):
            b.init_and(p, q, g[i])
    prefix = list(D) + list(g)
    forms = old.ref.norm_forms(dag['K'])
    w = old.ref.inverse3_virtual(b, prefix, forms)
    source = prefix + list(w)
    outputs = dag['outputs'][:6]
    out = b.alloc_qubits(6)
    for j, expression in enumerate(outputs):
        old.ref.form_xor(b, source, expression & 65535, out[j])
    for i, (left, right) in enumerate(dag['gates']):
        vector = sum(((expression >> (16+i)) & 1) << j for j, expression in enumerate(outputs))
        if vector:
            with old.ref.expose_pair(b, source, left, right) as (p, q):
                old.rankone_xor(b, p, q, out, vector)

    old.linear_inplace(b, out, new.FROM6)
    b.cx(x[6:], x[:6])
    old.phase_product_quantum(b, x[:6], out, L[:6])
    old.phase_product_quantum(b, x[6:], out, L[6:])
    b.cx(x[6:], x[:6])
    if zero_mask is not None:
        # The seventh coordinate of the same DAG is exactly [D=0]=[x=0].
        old.phase_outputs_classical(b, source, [dag['outputs'][6]], dag['gates'], [zero_mask])

    measured = b.alloc_bits(6)
    b.hmr(out, measured)
    b.free(out)
    mt = old.classical_transpose(b, measured, new.FROM6)
    b.free(measured)
    old.phase_outputs_classical(b, source, outputs, dag['gates'], mt)
    b.free(mt)
    wm = b.alloc_bits(3)
    b.hmr(w, wm)
    b.free(w)
    old.ref.phase_inverse3_virtual(b, prefix, forms, wm)
    b.free(wm)
    for i, (left, right) in reversed(list(enumerate(dag['raw_gates']))):
        with old.ref.expose_pair(b, D, left, right) as (p, q):
            b.del_and(p, q, g[i])
    b.free(g)
    old.linear_inplace(b, D, new.FROM6)
    old.ar._erase_norm(b, x, D, K12)
    b.free(D)
    old.linear_inplace(b, L, old.inverse_columns(transpose))
    old.linear_inplace(b, x, frm12)


def build(*, mask=1, zero=False, quantum=False, modules=None):
    b = km.CircuitBuilder()
    x = b.alloc_qubits(12)
    if quantum:
        L = b.alloc_qubits(12)
    else:
        L = b.alloc_bits(12)
        b.bit_store(L, False)
        for i in range(12):
            if (mask >> i) & 1:
                b.x(L[i])
    zm = None
    if zero:
        zm = b.alloc_bits(1)[0]
        b.bit_store(zm, True)
    phase_inverse12(b, x, L, zm, modules=modules)
    return b.finish_circuit()


def source_hashes(root):
    return {str(Path(m.__file__).resolve().relative_to(root)): hashlib.sha256(Path(m.__file__).read_bytes()).hexdigest()
            for m in list(sys.modules.values()) if getattr(m, '__file__', None)
            and Path(m.__file__).resolve().is_relative_to(root)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream-root', type=Path, default=DEFAULT_UPSTREAM)
    parser.add_argument('--output-dir', type=Path, default=HERE / 'evidence')
    args = parser.parse_args()
    modules = load_upstream(args.upstream_root)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    report = {'upstream_commit': UPSTREAM_COMMIT, 'circuits': {}}
    for label, options in [('phase33', {}), ('phase33_zero', {'zero': True}), ('phase63_quantum', {'quantum': True})]:
        circuit = build(modules=modules, **options)
        text = str(circuit)
        (args.output_dir / f'{label}.kmx').write_text(text)
        stats = circuit.operation_statistics()
        report['circuits'][label] = {'sha256': hashlib.sha256(text.encode()).hexdigest(), 'qubits': circuit.num_qubits,
            'bits': circuit.num_bits, 'statistics': str(stats)}
    report['source_files_sha256'] = source_hashes(modules[0])
    (args.output_dir / 'generation.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report['circuits'], indent=2))


if __name__ == '__main__':
    main()
