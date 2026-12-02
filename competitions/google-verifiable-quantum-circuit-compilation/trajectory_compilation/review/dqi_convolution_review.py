"""Independent exact review of the retained DQI convolution chart.

Uses no DQI extraction, tensor, matrix, or field-arithmetic helper.  The actual
4,997-line block and the reported map are compared on a determining family
for degree-two Boolean maps on their complete 84-wire support.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
from itertools import combinations
import json
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def positions(value):
    while value:
        low = value & -value
        yield low.bit_length() - 1
        value ^= low


def rank(vectors):
    pivots = {}
    for value in vectors:
        while value:
            p = value.bit_length() - 1
            if p not in pivots:
                pivots[p] = value
                break
            value ^= pivots[p]
    return len(pivots)


def review(report_path, parent_block, current_block, snapshot_path):
    report_bytes = report_path.read_bytes()
    report = json.loads(report_bytes)
    raw = parent_block.read_bytes()
    if raw != current_block.read_bytes():
        raise ValueError("The two literal source blocks differ")
    if hashlib.sha256(raw).hexdigest() != report["source"]["literal_window_sha256"]:
        raise ValueError("The reported literal block binding differs")
    operations = []
    for line in raw.splitlines():
        t = line.decode().split()
        if t[0] not in {"CX", "CCX"} or len(t) != {"CX": 3, "CCX": 4}[t[0]]:
            raise ValueError("The reviewed block is not a pure CNOT/Toffoli value map")
        operations.append((t[0], tuple(int(q[1:]) for q in t[1:])))
    support = sorted({q for _, wires in operations for q in wires})
    support_mask = sum(1 << q for q in support)
    n = len(support)
    probes = [0] + [1 << q for q in support]
    probes.extend((1 << a) | (1 << b) for a, b in combinations(support, 2))
    columns = [0] * 900
    for index, probe in enumerate(probes):
        for q in positions(probe):
            columns[q] |= 1 << index
    actual = columns.copy()
    final_linear = [1 << q for q in range(900)]
    nonlinear = [0] * 900
    ccx = 0
    for op, wires in operations:
        if op == "CX":
            a, b = wires
            actual[b] ^= actual[a]
            final_linear[b] ^= final_linear[a]
            nonlinear[b] ^= nonlinear[a]
        else:
            a, b, c = wires
            if nonlinear[a] or nonlinear[b]:
                raise ValueError("Degree-two premise fails: a Toffoli consumes nonlinear data")
            actual[c] ^= actual[a] & actual[b]
            nonlinear[c] ^= 1 << ccx
            ccx += 1
    reported_linear = [int(row, 16) for row in report["final_cnot_matrix_rows_hex"]]
    if final_linear != reported_linear or rank(final_linear) != 900:
        raise ValueError("The final CNOT matrix or its invertibility differs")

    modulus = int(report["field_modulus_hex"], 16)
    width = modulus.bit_length() - 1

    def multiply(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & (1 << width):
                a ^= modulus
        return result

    def remainder(a, b):
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        return a

    # Any reducible degree-12 polynomial has a factor of degree at most six.
    factor_trials = 0
    for degree in range(1, width // 2 + 1):
        for lower in range(1 << degree):
            factor_trials += 1
            if not remainder(modulus, (1 << degree) | lower):
                raise ValueError("The reported field modulus is reducible")

    def combine(vectors, mask):
        result = 0
        for i in positions(mask):
            result ^= vectors[i]
        return result

    def field_product(left, right):
        output = [0] * width
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                value = a & b
                for k in positions(multiply(1 << i, 1 << j)):
                    output[k] ^= value
        return output

    def constant_product(coefficient, word):
        output = [0] * width
        for i, value in enumerate(word):
            for j in positions(multiply(coefficient, 1 << i)):
                output[j] ^= value
        return output

    def plus(*words):
        return [combine([word[i] for word in words], (1 << len(words)) - 1)
                for i in range(width)]

    covectors = [[int(v, 16) for v in word] for word in report["input_covectors_hex"]]
    directions = [[int(v, 16) for v in word] for word in report["result_directions_hex"]]
    flat_covectors, flat_directions = sum(covectors, []), sum(directions, [])
    if rank(flat_covectors) != 48 or rank(flat_directions) != 36:
        raise ValueError("The reported control/output ranks differ")
    if any(value & ~support_mask for value in flat_covectors + flat_directions):
        raise ValueError("The report depends on variables outside the actual block support")
    if any((u & v).bit_count() & 1 for u in flat_covectors for v in flat_directions):
        raise ValueError("The output shear changes an input covector")
    a, b, c, d = [[combine(columns, row) for row in word] for word in covectors]
    k = int(report["k_hex"], 16)
    t = int(report["convolution_chart"]["k_inverse_hex"], 16)
    coefficient = int(report["convolution_chart"]["square_coefficient_hex"], 16)
    if not k or multiply(k, t) != 1 or coefficient != multiply(1 ^ k, multiply(t, t)):
        raise ValueError("A reported field coefficient differs")
    products = [field_product(a, b), field_product(c, d),
                field_product(plus(a, constant_product(k, plus(b, d))), plus(a, c, d))]
    shear = columns.copy()
    for word, bank in zip(products, directions, strict=True):
        for value, direction in zip(word, bank, strict=True):
            for q in positions(direction):
                shear[q] ^= value
    expected = [combine(shear, row) for row in final_linear]
    if actual != expected:
        raise ValueError("The actual degree-two block differs from the reported field map")
    for q in range(900):
        if q not in support and final_linear[q] != 1 << q:
            raise ValueError("An unprobed outside wire is not an identity wire")

    def native(value):
        aa, bb, cc, dd = value
        return (multiply(aa, bb), multiply(cc, dd),
                multiply(aa ^ multiply(k, bb ^ dd), aa ^ cc ^ dd))

    def transformed(value):
        aa, bb, cc, dd = value
        u0, u1, v0, v1 = aa, cc ^ dd, bb, multiply(t, cc) ^ multiply(1 ^ t, dd)
        if (u0, v0, multiply(1 ^ t, u1) ^ v1, multiply(t, u1) ^ v1) != tuple(value):
            raise ValueError("The displayed inverse GL4 map differs")
        p0, p1, p2 = multiply(u0, v0), multiply(u0, v1) ^ multiply(u1, v0), multiply(u1, v1)
        return (p0, p2 ^ multiply(coefficient, multiply(u1, u1)) ^ multiply(v1, v1),
                multiply(k, p0 ^ p1 ^ p2) ^ multiply(u0 ^ u1, u0 ^ u1))

    field_probes = [0] + [1 << i for i in range(48)]
    field_probes.extend((1 << i) | (1 << j) for i, j in combinations(range(48), 2))
    for probe in field_probes:
        value = [(probe >> (width * j)) & ((1 << width) - 1) for j in range(4)]
        if native(value) != transformed(value):
            raise ValueError("The convolution identity differs")
    square_columns = [multiply(1 << i, 1 << i) for i in range(width)]
    for value in range(1 << width):
        if multiply(value, value) != combine(square_columns, value):
            raise ValueError("Squaring is not the declared binary-linear map")
    if rank(square_columns) != width:
        raise ValueError("Field squaring is not invertible")
    snapshot = json.loads(snapshot_path.read_text())
    if digest(snapshot_path) != report["affine_history"]["snapshot_sha256"]:
        raise ValueError("The affine snapshot binding differs")
    snapshot_rows = [sum(1 << i for i in row) for row in snapshot["snapshot_formal_supports"]]
    if rank([1] + [snapshot_rows[q] for q in support]) - 1 != 60:
        raise ValueError("The retained formal affine rank differs")
    source = report["source"]
    if source["current_last_line"] - source["current_first_line"] + 1 != len(operations):
        raise ValueError("Current inclusive interval length differs")
    if source["parent_last_line"] - source["parent_first_line"] + 1 != len(operations):
        raise ValueError("Parent inclusive interval length differs")
    if snapshot["snapshot_line"] + 1 != source["current_first_line"]:
        raise ValueError("Snapshot and block boundary declarations differ")
    if report_path.read_bytes() != report_bytes:
        raise ValueError("Reviewed report changed during the review")
    return {
        "status": "PASS_INDEPENDENT_EXACT_POLYNOMIAL_AND_ALGEBRA_REVIEW",
        "reviewer": "refresh_math_inverse", "review_script_sha256": digest(Path(__file__)),
        "reviewed_report_sha256": hashlib.sha256(report_bytes).hexdigest(),
        "reviewed_implementation_sha256": digest(report_path.with_suffix(".py")),
        "literal_block_sha256": hashlib.sha256(raw).hexdigest(),
        "source_block_lines": len(operations), "source_operations": dict(Counter(op for op, _ in operations)),
        "native_block_identity": {
            "method": "Independent exact bit-parallel execution on zero, every support basis vector, and every support basis pair",
            "active_physical_wires": n, "determining_probes": len(probes),
            "degree_at_most_two_verified": True, "all_Toffoli_controls_linear": True,
            "outside_support_wires_are_identity": True,
            "scope": "Complete 900-wire ambient Boolean map by degree-two determination plus identity on untouched wires",
            "final_CNOT_matrix_rank": 900, "control_covector_rank": 48,
            "result_direction_rank": 36, "control_output_pairings_all_zero": True,
        },
        "field": {"modulus": hex(modulus), "degree": width,
                  "irreducibility_method": "No monic factor of degrees one through six",
                  "factor_trials": factor_trials, "k": hex(k), "k_inverse": hex(t),
                  "square_correction_coefficient": hex(coefficient)},
        "convolution_identity": {
            "input_GL4_determinant": "1", "output_product_coordinate_determinant": hex(k),
            "independent_complete_degree_two_probes": len(field_probes),
            "probe_sufficiency": "A degree-two Boolean polynomial is determined by f(0), f(e_i), f(e_i+e_j); count is 1+48+C(48,2)=1177",
            "bilinear_probe_sufficiency": "Two bilinear maps on 12-by-12 binary coordinates agree everywhere if they agree on all 144 ordered basis pairs",
            "squaring_linear_coordinate_checks": 1 << width, "squaring_binary_rank": width,
            "qualification": "Squaring is F2-linear, generally not F4096-linear; the field-linear input/output transformation also requires the displayed free binary-linear square corrections",
        },
        "source_intervals": {
            "convention": "One-based inclusive physical KMX lines",
            "current": [source["current_first_line"], source["current_last_line"]],
            "parent": [source["parent_first_line"], source["parent_last_line"]],
            "literal_parent_current_bytes_equal": True,
            "snapshot_pre_line": snapshot["snapshot_line"],
            "tracker_semantics": "lifetime_pack.cc increments its one-based line counter and captures the snapshot before processing that line",
            "snapshot_boundary": "One intervening declared diagonal CZ leaves basis values unchanged; its phase is outside the value-map certificate",
            "membership_scope": "Fresh full-source extraction was not repeated. Membership uses the retained source bindings and the DQI agent's extraction provenance; the literal blocks and interval lengths were independently checked",
        },
        "affine_history": {"formal_affine_rank": 60,
                           "qualification": "Rank is in the retained conservative formal-coordinate model, not a claim of independent reachable nonlinear inputs"},
        "conclusion": "The algebra and determining families are valid. This certifies the displayed value-map reconception; it does not certify a lower-cost circuit, measurement-record removal, a complete instrument replacement, or a leaderboard improvement.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--parent-block", type=Path, required=True)
    parser.add_argument("--current-block", type=Path, required=True)
    parser.add_argument("--snapshot", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = review(args.report, args.parent_block, args.current_block, args.snapshot)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "source_probe_count": result["native_block_identity"]["determining_probes"],
                      "convolution_probe_count": result["convolution_identity"]["independent_complete_degree_two_probes"]}))


if __name__ == "__main__":
    main()
