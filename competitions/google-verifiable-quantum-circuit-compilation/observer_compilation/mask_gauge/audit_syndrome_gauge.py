"""Exact necessary-condition audit of all 70 syndrome gauges on the native DQI mask.

The obstruction concerns the Boolean degree of the particular all-monic-locator
residue extension. It is not a gate lower bound or a lower bound on extensions
restricted to physically reachable decoder inputs.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "dqi"))
from cartier import F, add, mul, scale, square, divmod_poly, mod

COMPETITION = HERE.parents[1]
sys.path.insert(0, str(COMPETITION / "dqi_research"))
from native_evaluator import OrganizerField

MODULUS = 0x1053
ORDER = 4095


def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def binary_mul(a, b):
    """Independent carryless GF(4096) multiplication, no logarithm tables."""
    product = 0
    while b:
        if b & 1:
            product ^= a
        b >>= 1
        a <<= 1
        if a & 4096:
            a ^= MODULUS
    return product


def binary_dot(a, b):
    total = 0
    for x, y in zip(a, b, strict=True):
        total ^= binary_mul(int(x), int(y))
    return total


def cyclic_inverse(polynomial):
    modulus = [1] + [0]*(ORDER-1) + [1]
    left, right = modulus, polynomial
    old, current = [0], [1]
    while right != [0]:
        q, remainder = divmod_poly(left, right)
        left, right = right, remainder
        old, current = current, add(old, mul(q, current))
    if len(left) != 1 or not left[0]:
        raise ValueError("The source C34 is not a unit on the nonzero field")
    inverse = mod(scale(old, F.inv(left[0])), modulus)
    inverse += [0]*(ORDER-len(inverse))
    return inverse


def independent_inverse_check(polynomial, inverse):
    result = [0]*ORDER
    products = 0
    for j, x in enumerate(polynomial):
        if not x:
            continue
        for i, y in enumerate(inverse):
            result[(i+j) % ORDER] ^= binary_mul(x, y)
            products += 1
    if result != [1] + [0]*(ORDER-1):
        raise AssertionError("Independent cyclic product does not equal one")
    return products


def row_reduce(matrix, target):
    """Exact elimination retaining the full row-combination certificate."""
    field = OrganizerField()
    rows, columns = matrix.shape
    work = np.column_stack((matrix, target, np.eye(rows, dtype=np.uint16)))
    rank = 0
    pivots = []
    for column in range(columns):
        choices = np.flatnonzero(work[rank:, column])
        if not len(choices):
            continue
        pivot = rank + int(choices[0])
        work[[rank, pivot]] = work[[pivot, rank]]
        work[rank] = field.div(work[rank], int(work[rank, column]))
        factors = work[:, column].copy()
        factors[rank] = 0
        work ^= field.mul(factors[:, None], work[rank][None, :])
        pivots.append(column)
        rank += 1
        if rank == rows:
            break
    bad = [i for i in range(rank, rows) if work[i, columns]]
    if bad:
        index = bad[0]
        witness = field.div(work[index, columns+1:], int(work[index, columns]))
        return rank, None, witness
    solution = np.zeros(columns, dtype=np.uint16)
    for row, column in enumerate(pivots):
        solution[column] = work[row, columns]
    return rank, solution, None


def audit():
    source = COMPETITION / "dqi_research/native_numerator_binding.npz"
    mask_path = HERE.parent / "dqi/native_mask_coefficients.npz"
    mask_receipt_path = HERE.parent / "dqi/full_mask_verification.json"
    prior = json.loads(mask_receipt_path.read_text())
    if prior["status"] != "PASS" or sha(source) != prior["source"]["native_numerator_map_sha256"]:
        raise ValueError("The source field chart differs from the checked full-mask receipt")
    with np.load(source, allow_pickle=False) as data:
        c34 = data["C34"].tolist()
    with np.load(mask_path, allow_pickle=False) as data:
        receiver = data["M_coefficients"].astype(np.uint16)
        events_sha = str(data["source_event_sha256"])
    receiver_digest = hashlib.sha256(receiver.astype("<u2").tobytes()).hexdigest()
    if receiver_digest != prior["full_mask"]["interpolated_mask_coefficients_sha256"]:
        raise ValueError("The actual native receiver coefficients changed")
    if events_sha != prior["full_mask"]["event_stream_sha256"]:
        raise ValueError("The mask archive is bound to a different native event stream")
    # All coefficient basis products independently agree with the table field.
    if any(binary_mul(1 << i, 1 << j) != F.mul(1 << i, 1 << j)
           for i in range(12) for j in range(12)):
        raise AssertionError("Organizer polynomial basis mismatch")
    c_squared = [0]*(2*len(c34)-1)
    c_squared[::2] = [binary_mul(x, x) for x in c34]
    if c_squared != square(c34):
        raise AssertionError("Source polynomial squaring differs between independent implementations")
    g = cyclic_inverse(c_squared)
    independent_products = independent_inverse_check(c_squared, g)
    exponents = sorted({k+j for k in range(ORDER) if k.bit_count() == 11
                        for j in range(35) if k+j < ORDER})
    if len(exponents) != 239:
        raise AssertionError("The degree-obstruction projection does not have 239 rows")
    matrix = np.asarray([[g[(degree-k) % ORDER] for k in range(70)] for degree in exponents],
                        dtype=np.uint16)
    target = receiver[exponents]
    rank, solution, witness = row_reduce(matrix, target)
    # The two low-degree receiver directions are exact gauge-kernel witnesses
    # on this high-index projection: C34^2*g=1 and X*C34^2*g=X.
    kernel0 = c_squared + [0]*(70-len(c_squared))
    kernel1 = [0] + c_squared + [0]*(69-len(c_squared))
    if any(binary_dot(row, kernel0) or binary_dot(row, kernel1) for row in matrix):
        raise AssertionError("The two explicit high-projection kernel relations failed")
    result = dict(
        status="PASS", field=dict(order=4096, polynomial_modulus_hex=hex(MODULUS),
                                  coordinate_order="least-significant bit = coefficient of X^0",
                                  independent_binary_product_basis_checks=144),
        source=dict(native_numerator_binding_sha256=sha(source),
                    native_mask_archive_sha256=sha(mask_path),
                    full_mask_receipt_sha256=sha(mask_receipt_path),
                    actual_M_coefficient_bytes_sha256=receiver_digest,
                    native_event_stream_sha256=events_sha,
                    receiver="gate-time native scan M(beta)=mu_beta P30(beta), not raw input mask"),
        gauge=dict(directions=70, direction_formula="G_k=X^(k-1)/C34^2 mod (X^4095-1), k=1..70",
                   syndrome_repair="Tr(sum a_k S_(k-1)), S_(k-1)=sum e_beta beta^k",
                   C34=c34, C34_squared=c_squared,
                   independent_cyclic_inverse_field_products=independent_products,
                   cyclic_inverse_coefficients_sha256=hashlib.sha256(np.asarray(g, dtype="<u2").tobytes()).hexdigest(),
                   matrix_shape=[239, 70], matrix_rank=rank,
                   projected_matrix_coefficients_sha256=hashlib.sha256(matrix.astype("<u2").tobytes()).hexdigest(),
                   column_kernel_dimension=70-rank,
                   explicit_kernel_polynomials=["C34^2", "X*C34^2"]),
        necessary_rows=dict(count=239, formula="union {k+j<=4094 : popcount(k)=11, 0<=j<=34}",
                            coefficient_indices=exponents),
        scope="Necessary-condition obstruction for degree reduction of the chosen all-monic residue extension under these 70 linear syndrome gauges; no circuit or promise-extension lower bound")
    if witness is not None:
        products = [binary_dot(witness, matrix[:, k]) for k in range(70)]
        witness_target = binary_dot(witness, target)
        if any(products) or witness_target != 1:
            raise AssertionError("Independent left-null inconsistency certificate failed")
        support = [(exponents[i], int(value)) for i, value in enumerate(witness) if value]
        result["outcome"] = "INCONSISTENT"
        result["augmented_rank"] = rank + 1
        result["certificate"] = dict(
            normalization="y*M=1", support_count=len(support),
            coefficient_index_and_field_weight=[list(pair) for pair in support],
            independently_checked_yG=products, independently_checked_yM=witness_target,
            meaning="Any gauge M+G*a retains a nonzero coefficient in the necessary 239-row projection")
    else:
        if any(binary_dot(row, solution) != int(value) for row, value in zip(matrix, target, strict=True)):
            raise AssertionError("Independent compatible-system check failed")
        result["outcome"] = "COMPATIBLE_NECESSARY_CONDITION_ONLY"
        result["augmented_rank"] = rank
        result["gauge_coefficients"] = solution.tolist()
    # This small projection explains why killing just the twelve unshifted
    # high-popcount exponents is an insufficient test.
    narrow_indices = [k for k in range(ORDER) if k.bit_count() == 11]
    narrow = np.asarray([[g[(degree-k) % ORDER] for k in range(70)] for degree in narrow_indices],
                        dtype=np.uint16)
    narrow_rank, narrow_solution, narrow_witness = row_reduce(narrow, receiver[narrow_indices])
    result["twelve_unshifted_rows"] = dict(rank=narrow_rank,
        compatible=narrow_witness is None,
        scope="Only the restriction a=n, b=1+d*t; not the full degree-drop condition")
    if narrow_witness is not None:
        narrow_products = [binary_dot(narrow_witness, narrow[:, k]) for k in range(70)]
        narrow_target = binary_dot(narrow_witness, receiver[narrow_indices])
        if any(narrow_products) or narrow_target != 1:
            raise AssertionError("The short independent obstruction certificate failed")
        result["twelve_unshifted_rows"].update(
            augmented_rank=narrow_rank+1,
            normalized_left_null_coefficient_index_and_field_weight=[
                [narrow_indices[i], int(x)] for i, x in enumerate(narrow_witness) if x],
            independently_checked_yG=narrow_products,
            independently_checked_yM=narrow_target,
            conclusion="Every one of these 70-parameter gauges retains degree 12 in the explicit residue extension, already on this restriction")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, default=HERE / "syndrome_gauge_audit.json")
    args = parser.parse_args()
    result = audit()
    args.receipt.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({k: result[k] for k in ("status", "outcome", "augmented_rank", "twelve_unshifted_rows")}))
    print(json.dumps(result["gauge"]))
    if "certificate" in result:
        print(json.dumps(result["certificate"]))
