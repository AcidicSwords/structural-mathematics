"""Independent exact audit of the proposed DQI field representation.

Checks all 2^24 input pairs, not the unprovided sampled claims in the note.
The polynomial-basis reference does not call the tower implementation.
This proves algebra; it does not turn an AND count into a clean circuit cost.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from functools import reduce
from operator import xor
from pathlib import Path
import time

import numpy as np


HERE = Path(__file__).resolve().parent


def poly_mul(a, b, degree=12, modulus=0x1053):
    answer = 0
    while b:
        if b & 1:
            answer ^= a
        b >>= 1
        a <<= 1
        if a >> degree:
            a ^= modulus
    return answer


def poly_pow(a, exponent, degree=12, modulus=0x1053):
    answer = 1
    while exponent:
        if exponent & 1:
            answer = poly_mul(answer, a, degree, modulus)
        a = poly_mul(a, a, degree, modulus)
        exponent >>= 1
    return answer


M8 = np.array([[poly_mul(a, b, 3, 0b1011) for b in range(8)]
               for a in range(8)], dtype=np.uint16)


def mul64(a, b):
    a0, a1, b0, b1 = a & 7, a >> 3, b & 7, b >> 3
    diagonal = M8[a1, b1]
    return (M8[a0, b0] ^ diagonal) | ((M8[a0, b1] ^ M8[a1, b0] ^ diagonal) << 3)


M64 = np.array([[mul64(a, b) for b in range(64)]
                for a in range(64)], dtype=np.uint16)


def mul4096(a, b):
    a0, a1, b0, b1 = a & 63, a >> 6, b & 63, b >> 6
    diagonal = M64[a1, b1]
    return (M64[a0, b0] ^ M64[8, diagonal]) | ((M64[a0, b1] ^ M64[a1, b0] ^ diagonal) << 6)


def power4096(a, exponent):
    result = 1
    while exponent:
        if exponent & 1:
            result = int(mul4096(result, a))
        a = int(mul4096(a, a))
        exponent >>= 1
    return result


def inverse8_anf(x):
    x0, x1, x2 = x & 1, x >> 1 & 1, x >> 2 & 1
    return ((x0 ^ x1 ^ x2 ^ (x1 & x2)) |
            ((x2 ^ (x0 & x1)) << 1) |
            ((x1 ^ x2 ^ (x0 & x2)) << 2))


INV8 = np.array([inverse8_anf(i) for i in range(8)], dtype=np.uint16)


def inverse64(x):
    x0, x1 = x & 7, x >> 3
    n = M8[x0, x0 ^ x1] ^ M8[x1, x1]
    ni = INV8[n]
    return M8[x0 ^ x1, ni] | (M8[x1, ni] << 3)


INV64 = np.array([inverse64(i) for i in range(64)], dtype=np.uint16)


def inverse4096(x):
    x0, x1 = x & 63, x >> 6
    n = M64[x0, x0 ^ x1] ^ M64[8, M64[x1, x1]]
    ni = INV64[n]
    return M64[x0 ^ x1, ni] | (M64[x1, ni] << 6)


TRACE8 = np.array([i ^ int(M8[i, i]) ^ int(M8[M8[i, i], M8[i, i]])
                   for i in range(8)], dtype=np.uint16)


def double_trace(a, b):
    a0, a1, b0, b1 = a & 63, a >> 6, b & 63, b >> 6
    d = M64[b0, b0 ^ b1] ^ M64[8, M64[b1, b1]]
    u = M64[a0, b1] ^ M64[a1, b0]
    d0, d1, u0, u1 = d & 7, d >> 3, u & 7, u >> 3
    n = M8[d0, d0 ^ d1] ^ M8[d1, d1]
    w = M8[u0, d1] ^ M8[u1, d0]
    return TRACE8[M8[w, INV8[n]]]


def array_flat_mul(a, b):
    a = np.array(a, dtype=np.uint16, copy=True)
    answer = np.zeros_like(a)
    for bit in range(12):
        if b >> bit & 1:
            answer ^= a
        top = (a >> 11).astype(bool)
        a <<= 1
        a[top] ^= 0x1053
    return answer


def run(output):
    started = time.perf_counter()
    assert all(int(M8[x, INV8[x]]) == bool(x) for x in range(8))
    assert all(int(M64[x, INV64[x]]) == bool(x) for x in range(64))
    assert set(TRACE8.tolist()) == {0, 1}
    # Irreducibility of t^2+t+c is equivalent to the absence of a root.
    assert all(int(M8[x, x]) ^ x ^ 1 for x in range(8))
    assert all(int(M64[x, x]) ^ x ^ 8 for x in range(64))
    assert power4096(1069, 12) ^ power4096(1069, 6) ^ power4096(1069, 4) ^ 1069 ^ 1 == 0
    columns = [power4096(1069, i) for i in range(12)]
    forward = np.array([reduce(xor, [columns[i] for i in range(12) if x >> i & 1], 0)
                        for x in range(4096)], dtype=np.uint16)
    assert len(set(forward.tolist())) == 4096
    backward = np.empty(4096, dtype=np.uint16)
    backward[forward] = np.arange(4096, dtype=np.uint16)
    flat_inverse = np.array([poly_pow(x, 4094) if x else 0 for x in range(4096)], dtype=np.uint16)
    flat_trace = np.zeros(4096, dtype=np.uint16)
    for x in range(4096):
        y = x
        acc = x
        for _ in range(11):
            y = poly_mul(y, y)
            acc ^= y
        assert acc in (0, 1)
        flat_trace[x] = acc
    assert all(int(inverse4096(int(forward[x]))) == int(forward[flat_inverse[x]]) for x in range(4096))
    a = np.arange(4096, dtype=np.uint16)
    trace_digest = hashlib.sha256()
    for b in range(4096):
        # Independent polynomial multiplication vs tower multiplication.
        direct_product = array_flat_mul(a, b)
        tower_product = mul4096(forward, int(forward[b]))
        assert np.array_equal(forward[direct_product], tower_product), ("product", b)
        reference = flat_trace[array_flat_mul(a, int(flat_inverse[b]))]
        candidate = double_trace(forward, int(forward[b]))
        assert np.array_equal(reference, candidate), ("double_trace", b)
        trace_digest.update(candidate.astype(np.uint8).tobytes())
    gram = [[int(TRACE8[M8[1 << r, 1 << s]]) for s in range(3)] for r in range(3)]
    report = {
        "status": "PASS_EXHAUSTIVE_TOWER_AND_DOUBLE_TRACE_ALGEBRA",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source": "User-supplied Gemini proposal; no supplied implementation or receipts were assumed valid.",
        "proposal_sha256": "bcf2adee1cf8f707ad0539d0b668f9e5edbf7f60ca59fabdedea06a9069d045f",
        "flat_modulus": "0x1053", "tower": ["a^3+a+1", "v^2+v+1", "z^2+z+v"],
        "flat_generator_image": 1069, "isomorphism_columns": columns,
        "irreducibility": {"gf8_root_checks": 8, "gf64_root_checks": 64},
        "gf8_inverse_anf_checks": 8, "gf64_inverse_checks": 64,
        "gf4096_inverse_checks": 4096,
        "field_product_pair_checks": 4096 ** 2,
        "double_trace_pair_checks": 4096 ** 2,
        "zero_denominator": "inv0(0)=0; extension checked separately and included in full domain",
        "trace_output_sha256": trace_digest.hexdigest(), "trace8_gram_matrix": gram,
        "formal_phase_readout": "(-1)^(w^T G q) is a CZ network and needs zero Toffolis while w and q are live.",
        "cost_scope": "No complete clean circuit or decoder improvement follows from the algebraic AND estimates.",
        "seconds": time.perf_counter() - started,
    }
    output.write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE / "tower_audit.json")
    result = run(parser.parse_args().output)
    print(json.dumps({key: result[key] for key in ("status", "field_product_pair_checks", "double_trace_pair_checks", "seconds")}, indent=2))
