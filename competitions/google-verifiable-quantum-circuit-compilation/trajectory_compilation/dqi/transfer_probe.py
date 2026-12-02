"""Extract the actual eight-layer DQI trajectory in one moving linear frame.

This is an exact source analysis, not a claimed optimized circuit.  Conjugating
each native nonlinear instruction by the prefix consisting of its CNOTs gives
one common coordinate system in which inter-layer operator products can be
tested without confusing independent layer bases.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

COMPETITION = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(COMPETITION / "dqi_research"))
from native_pencils import Basis, WINDOWS, canonical_rows, positions, compose, inverse, cyclic_basis, apply

N = 900
WINDOW_SHA = "b152c2324ebe36f7760f19fb9b5da0a2fedb12a68ec2ae4e99e18fc0a49d270b"


def digest_rows(rows):
    return hashlib.sha256(b"".join(int(r).to_bytes(113, "little") for r in rows)).hexdigest()


def annihilates(covectors, vectors):
    return all((u & w).bit_count() % 2 == 0 for u in covectors for w in vectors)


def extract(path):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != WINDOW_SHA:
        raise ValueError("Unrecognized literal forward-window source")
    spans = WINDOWS["forward"]
    begin, finish = spans[0][0], spans[-1][1]
    lines = raw.splitlines()
    if len(lines) != finish - begin + 1:
        raise ValueError("Wrong source interval length")
    rows = [1 << i for i in range(N)]
    columns_inverse = rows.copy()
    layers = [[] for _ in spans]
    index = 0
    cnot_count = 0
    for offset, line in enumerate(lines):
        number = begin + offset
        while index+1 < len(spans) and number >= spans[index+1][0]:
            index += 1
        t = line.split()
        if t[0] == b"CX" and len(t) == 3:
            a, b = (int(x[1:]) for x in t[1:])
            rows[b] ^= rows[a]
            columns_inverse[a] ^= columns_inverse[b]
            cnot_count += 1
        elif t[0] == b"CCX" and len(t) == 4:
            a, b, c = (int(x[1:]) for x in t[1:])
            if not spans[index][0] <= number <= spans[index][1]:
                raise ValueError("Charged operation outside known layer")
            layers[index].append((rows[a], rows[b], columns_inverse[c]))
        else:
            raise ValueError((number, line))
    # A row of L paired with a column of L^-1 gives the appropriate unit entry.
    if any(((row & col).bit_count() & 1) != int(i == j)
           for i, row in enumerate(rows) for j, col in enumerate(columns_inverse)):
        raise AssertionError("Moving linear frame/inverse disagree")
    return layers, rows, cnot_count


def analyze(path):
    layers, final_linear, cx = extract(path)
    bases = []
    for layer in layers:
        if len(layer) != 1134:
            raise AssertionError("Wrong native layer size")
        bases.append(tuple(canonical_rows([term[j] for term in layer]) for j in range(3)))
    coefficients = canonical_rows([u for a, _, _ in bases for u in a])
    outputs = canonical_rows([w for _, _, o in bases for w in o])
    all_values = canonical_rows([v for _, b, _ in bases for v in b])
    report = {
        "scope": "Exact common-frame source analysis; no gate reduction claimed",
        "source_window_sha256": WINDOW_SHA,
        "source_parent_kmb_sha256": "3fb3bafb43fe78f55c2d3f8b8ca996dd20738f177992cef3fca227b481ffcc0f",
        "first_parent_kmx_line": WINDOWS["forward"][0][0],
        "last_parent_kmx_line": WINDOWS["forward"][-1][1],
        "cx": cx,
        "ccx": sum(map(len, layers)),
        "common_coefficient_rank": len(coefficients),
        "common_output_rank": len(outputs),
        "common_value_covector_rank": len(all_values),
        "coefficient_plus_value_covector_rank": len(Basis(coefficients+all_values).raw),
        "all_coefficients_fixed_by_all_layers": annihilates(coefficients, outputs),
        "layers": [],
        "output_space_equalities": [[a[2] == b[2] for b in bases] for a in bases],
        "value_space_equalities": [[a[1] == b[1] for b in bases] for a in bases],
        "coefficient_value_pairing_ranks": [],
    }
    for i, (a, b, o) in enumerate(bases):
        report["layers"].append({
            "index": i, "dimensions": [len(a), len(b), len(o)],
            "own_controls_unchanged": annihilates(a+b, o),
            "short_basis_sha256": digest_rows(a),
            "long_basis_sha256": digest_rows(b),
            "output_basis_sha256": digest_rows(o),
        })
        report["coefficient_value_pairing_ranks"].append([
            len(Basis([sum(((v & w).bit_count() & 1) << j for j, w in enumerate(bo))
                       for v in b]).raw)
            for _, _, bo in bases
        ])
    return report, layers, bases, final_linear


def common_algebra(layers, bases):
    """Express every coefficient operator on the same two actual data ports."""
    matrices = []
    for i, layer in enumerate(layers):
        short = Basis(canonical_rows([u for u, _, _ in layer[:42]]) +
                      canonical_rows([u for u, _, _ in layer[42:84]]))
        source = Basis(bases[i][1])
        target = bases[1 - i % 2][1]
        terms = [[0] * 312 for _ in range(24)]
        for u, v, w in layer:
            left = short.coordinates(u)
            right = source.coordinates(v)
            output = sum(((t & w).bit_count() & 1) << j for j, t in enumerate(target))
            for j in positions(output):
                for k in positions(left):
                    terms[k][j] ^= right
        matrices.append(terms)
    bridge = matrices[0][0]
    bridge_inverse = inverse(bridge)
    normalized = [[compose(m, bridge_inverse) if i % 2 == 0 else compose(bridge, m)
                   for m in layer] for i, layer in enumerate(matrices)]
    if normalized[0][0] != [1 << i for i in range(312)]:
        raise AssertionError("Port bridge failed")
    generator = normalized[0][12]
    seed, cyclic, modulus = cyclic_basis(generator)
    coordinates = []
    for i, layer in enumerate(normalized):
        row = []
        for j, m in enumerate(layer):
            if compose(m, generator) != compose(generator, m):
                return {"common_commutative_algebra": False, "first_noncommuting_layer": i,
                        "first_noncommuting_coefficient": j}
            row.append(cyclic.coordinates(apply(m, seed)))
        coordinates.append(row)
    return {"common_commutative_algebra": True,
            "generator_minimal_polynomial": hex(modulus),
            "all_coefficient_operator_span_rank": len(Basis([x for row in coordinates for x in row]).raw),
            "coefficient_polynomials": [[hex(x) for x in row] for row in coordinates]}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source_window", type=Path)
    p.add_argument("--receipt", type=Path)
    p.add_argument("--common-algebra", action="store_true")
    args = p.parse_args()
    report, layers, bases, _ = analyze(args.source_window)
    if args.common_algebra:
        report["common_algebra"] = common_algebra(layers, bases)
    text = json.dumps(report, indent=2)+"\n"
    if args.receipt:
        args.receipt.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
