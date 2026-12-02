"""Source-seed and independently check COMM searches for the native DQI block.

COMM preserves the square-free quadratic tensor.  This checker also computes
the exact binary-linear correction needed to recover the complete Boolean map.
Discovery is untrusted; equality here is coefficientwise over F2.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np

from history_fit import extract, combo
from native_pencils import Basis, positions, polynomial_divide, polynomial_multiply


CASE = "0001"  # Polytof requires a four-digit numeric case ID.


def load_native(block, chart):
    report = json.loads(chart.read_text())
    if hashlib.sha256(block.read_bytes()).hexdigest() != report["source"]["literal_window_sha256"]:
        raise ValueError("Wrong source block")
    inputs = [int(v, 16) for word in report["input_covectors_hex"] for v in word]
    outputs = [int(v, 16) for word in report["result_directions_hex"] for v in word]
    ib, ob = Basis(inputs), Basis(outputs)
    assert len(ib.raw) == 48 and len(ob.raw) == 36
    terms, _ = extract(block)
    local = [(ib.coordinates(u), ib.coordinates(v), ob.coordinates(w)) for u, v, w in terms]
    return local, inputs, outputs


def polynomial(terms):
    """Return48 linear and1128 square-free quadratic output coefficient words."""
    linear = [0] * 48
    quadratic = [0] * (48 * 47 // 2)
    for u, v, w in terms:
        if u >> 48 or v >> 48 or w >> 36:
            raise ValueError("Candidate exceeds the source chart dimensions")
        for i in positions(u & v):
            linear[i] ^= w
        for i in positions(u):
            for j in positions(v):
                if i != j:
                    low, high = sorted((i, j))
                    quadratic[high * (high - 1) // 2 + low] ^= w
    return linear, quadratic


def convolution_seed(native, chart):
    report = json.loads(chart.read_text())
    modulus = int(report["field_modulus_hex"], 16)
    k = int(report["k_hex"], 16)
    ki = int(report["convolution_chart"]["k_inverse_hex"], 16)

    def mul(a, b):
        return polynomial_divide(polynomial_multiply(a, b), modulus)[1]

    def scale_forms(word, scalar):
        return [sum(((mul(scalar, 1 << j) >> i) & 1) << (word * 12 + j)
                    for j in range(12)) for i in range(12)]

    a = scale_forms(0, 1)
    b = scale_forms(1, 1)
    c = scale_forms(2, 1)
    d = scale_forms(3, 1)
    u1 = [x ^ y for x, y in zip(c, d)]
    v1 = [x ^ y for x, y in zip(scale_forms(2, ki), scale_forms(3, 1 ^ ki))]
    up = [x ^ y for x, y in zip(a, u1)]
    vp = [x ^ y for x, y in zip(b, v1)]
    result = []
    for u, v, w in native[:42]:
        assert not u >> 12 and v == (v >> 12) << 12 and not v >> 24 and not w >> 12
        right = v >> 12
        result.append((combo(a, u), combo(b, right), w))
        result.append((combo(u1, u), combo(v1, right), w << 12))
        result.append((combo(up, u), combo(vp, right), mul(k, w) << 24))
    assert polynomial(result)[1] == polynomial(native)[1]
    return result


def export_case(block, chart, work):
    terms, _, _ = load_native(block, chart)
    seeds = [terms, convolution_seed(terms, chart)]
    _, quadratic = polynomial(terms)
    tensor = [(48, 48, 36)]
    for j in range(48):
        for i in range(j):
            for k in positions(quadratic[j * (j - 1) // 2 + i]):
                tensor.append((i, j, k))
    destination = work / "data/tensors"
    pool = work / "data/cpd/comm"
    destination.mkdir(parents=True, exist_ok=True)
    pool.mkdir(parents=True, exist_ok=True)
    tensor_path = destination / (CASE + ".npy")
    pool_path = pool / (CASE + "-00126.npy")
    np.save(tensor_path, np.array(tensor, dtype=np.int64))
    np.save(pool_path, np.array([[value for term in seed for v in term for value in (v, 0)]
                                for seed in seeds], dtype=np.uint64))
    return {"case": CASE, "native_terms": len(terms), "seeds": ["literal native126", "proved convolution126"],
            "quadratic_coefficients": len(tensor) - 1,
            "tensor_sha256": hashlib.sha256(tensor_path.read_bytes()).hexdigest(),
            "pool_sha256": hashlib.sha256(pool_path.read_bytes()).hexdigest()}


def read_pool(path):
    array = np.load(path, allow_pickle=False)
    if array.dtype != np.uint64 or array.ndim != 2 or array.shape[1] % 6:
        raise ValueError("Expected the two-word COMM pool format")
    for row in array:
        values = [int(row[i]) | (int(row[i + 1]) << 64) for i in range(0, len(row), 2)]
        yield list(zip(values[0::3], values[1::3], values[2::3]))


def verify_pool(block, chart, pool):
    original, _, _ = load_native(block, chart)
    linear, quadratic = polynomial(original)
    results = []
    for terms in read_pool(pool):
        candidate_linear, candidate_quadratic = polynomial(terms)
        if candidate_quadratic != quadratic:
            raise ValueError("Candidate changed an exact quadratic coefficient")
        correction = [a ^ b for a, b in zip(linear, candidate_linear)]
        results.append({"rank": len(terms), "linear_correction_columns_hex": [hex(v) for v in correction]})
    return {"pool_sha256": hashlib.sha256(pool.read_bytes()).hexdigest(),
            "candidates": results, "coefficientwise_quadratic_check": "PASS",
            "scope": "The displayed linear correction is mandatory before any coherent circuit replacement"}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("export", "verify"))
    p.add_argument("block", type=Path)
    p.add_argument("chart", type=Path)
    p.add_argument("target", type=Path)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    result = (export_case(args.block, args.chart, args.target) if args.mode == "export"
              else verify_pool(args.block, args.chart, args.target))
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
