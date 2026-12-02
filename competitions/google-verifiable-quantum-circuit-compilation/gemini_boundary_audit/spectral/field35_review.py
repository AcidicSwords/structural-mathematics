"""Independent read-only review of the emitted 420-wire Fourier circuit."""
import hashlib
import json
import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path, required=True)
parser.add_argument('--kickmix-root', type=Path)
args = parser.parse_args()
if args.output.exists():
    raise FileExistsError('refusing to overwrite a retained review')


def mult(a, b):
    # Distinct reference: full carryless convolution, then long reduction.
    raw = 0
    for k in range(12):
        if (b >> k) & 1:
            raw ^= a << k
    for k in range(22, 11, -1):
        if (raw >> k) & 1:
            raw ^= 0x1053 << (k-12)
    return raw


def power(a, k):
    result = 1
    for _ in range(k):
        result = mult(result, a)
    return result


def xors(xs):
    out = 0
    for x in xs:
        out ^= x
    return out


data = (ROOT/'field35.kmx').read_bytes()
gates = []
for line in data.decode().splitlines():
    if line.startswith('#') or not line.strip():
        continue
    m = re.fullmatch(r'CX q(\d+) q(\d+)', line)
    assert m, line
    c, t = map(int, m.groups())
    assert 0 <= c < 420 and 0 <= t < 420 and c != t
    gates.append((c, t))

# Each wire contains its values over all420 basis inputs, packed as a big int.
wires = [1 << i for i in range(420)]
for c, t in gates:
    wires[t] ^= wires[c]
root = power(2, 117)
assert root == 2739
roots = [power(root, k) for k in range(35)]
assert len(set(roots)) == 35 and power(root, 35) == 1
expected_rows = [0] * 420
for k, at in enumerate(roots):
    coeff = 1
    for j in range(35):
        for bit in range(12):
            val = mult(coeff, 1 << bit)
            for b in range(12):
                if (val >> b) & 1:
                    expected_rows[12*k+b] ^= 1 << (12*j+bit)
        coeff = mult(coeff, at)
assert wires == expected_rows
for c, t in reversed(gates):
    wires[t] ^= wires[c]
assert wires == [1 << i for i in range(420)]

mapping_checks = 0
for j1 in range(5):
    for j2 in range(7):
        for k1 in range(5):
            for k2 in range(7):
                assert ((7*j1+5*j2)*(21*k1+15*k2) - 7*j1*k1 - 5*j2*k2) % 35 == 0
                mapping_checks += 1

# Affine-bilinear field basis certificate for the feedback identity for ALL
# monic35 degree locators, including nonsplit/repeated/zero-constant cases.
matrix = [[power(at, j) for j in range(35)] for at in roots]
conjugation_checks = 0
for dj in (-1, *range(35)):
    # dj=-1 is D=X^35; otherwise D=X^35+X^dj.
    d_at = [1 ^ (power(at, dj) if dj >= 0 else 0) for at in roots]
    for vj in range(35):
        z = [row[vj] for row in matrix]
        feedback = xors(mult(at, val) for at, val in zip(roots, z))
        assert feedback == (1 if vj == 34 else 0)
        actual = [mult(at, val) ^ mult(delta, feedback)
                  for at, val, delta in zip(roots, z, d_at)]
        if vj < 34:
            expected = [row[vj+1] for row in matrix]
        elif dj < 0:
            expected = [0] * 35
        else:
            expected = [row[dj] for row in matrix]
        assert actual == expected
        conjugation_checks += 1

receipt = {
    'status': 'PASS',
    'checker_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'reviewed_producer_sha256': hashlib.sha256((ROOT/'field35.py').read_bytes()).hexdigest(),
    'circuit_sha256': hashlib.sha256(data).hexdigest(),
    'parser': 'independent strict CX-only text parser; not official Kickmix runtime',
    'CNOTs': len(gates), 'qubits': 420, 'basis_inputs': 420,
    'inverse_basis_inputs': 420, 'GoodThomas_index_identities': mapping_checks,
    'affine_bilinear_field_basis_pairs_for_companion': conjugation_checks,
    'scope': 'Fixed emitted transform and general companion feedback identity; no full quantum oracle or speedup claim',
}
if args.kickmix_root:
    import numpy as np
    runtime_root = args.kickmix_root
    if (runtime_root/'kickmix'/'kickmix.so').exists():
        runtime_root = runtime_root/'kickmix'
    sys.path.insert(0, str(runtime_root))
    import kickmix as km
    # Validate the emitted artifact in the native runtime as well. Padding the
    # batch to448 leaves28 explicit all-zero inputs alongside420 basis inputs.
    circuit = km.Circuit.from_file(str(ROOT/'field35.kmx'))
    assert circuit.num_qubits == 420
    shots = 448
    inputs = np.zeros((420, shots), dtype=bool)
    inputs[:, :420] = np.eye(420, dtype=bool)
    expected = np.zeros_like(inputs)
    for row, word in enumerate(expected_rows):
        expected[row, :420] = [(word >> bit) & 1 for bit in range(420)]
    qs = km.array([km.q(i) for i in range(420)])
    sim = km.Simulator(batch_size=shots, seed=20261202)
    sim.write_across_shots(qs, inputs)
    sim.do(circuit)
    assert np.array_equal(sim.read_across_shots(qs), expected)
    inverse = km.Circuit('\n'.join(f'CX q{c} q{t}' for c, t in reversed(gates)))
    sim.do(inverse)
    assert np.array_equal(sim.read_across_shots(qs), inputs)
    runtime_path = Path(km.__file__).resolve()
    receipt['native_runtime'] = {
        'runtime_sha256': hashlib.sha256(runtime_path.read_bytes()).hexdigest(),
        'basis_shots': 420, 'zero_padding_shots': 28,
        'basis_and_return_verified': True, 'qubits': circuit.num_qubits,
        'scope': 'Native parser/simulation of fixed coordinate transform; not a competition-score replay',
    }
args.output.write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps(receipt, indent=2))
