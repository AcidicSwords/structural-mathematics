"""Check and compile a fixed-tree, low-rank chemistry lookup witness."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import zipfile

import numpy as np

from check_total_xor import prove
from compile_even_words import append_banked_correction
from native_product_rank import pack
from projective_tree import minimum_writes


def plane_lower_bound(column):
    """Optimal independent mixed-product price, including the partial final bank."""
    n = len(column)
    complete, tail = divmod(n, 16)
    rows = column[: complete * 16].reshape(complete, 16)
    mixed = rows ^ rows[:1] ^ rows[:, :1] ^ rows[0, 0]
    mask = (1 << tail) - 1
    # Test whether the restricted last row belongs to the restriction of
    # the complete row span. If it does, a completion preserves rank.
    full, restricted = {}, {}

    def insert(system, vector):
        while vector:
            p = vector.bit_length()
            if p not in system:
                system[p] = vector
                return True
            vector ^= system[p]
        return False

    for v in mixed:
        row = pack(v)
        insert(full, row)
        insert(restricted, row & mask)
    rank = len(full)
    if tail:
        last = (
            column[complete * 16 :]
            ^ rows[0, :tail]
            ^ column[complete * 16]
            ^ rows[0, 0]
        )
        rank += insert(restricted, pack(last))
    return (rank + 1) // 2


def change_basis(forms):
    """CNOT row operations reducing an invertible output chart to the identity."""
    matrix = [int(row) for row in forms]
    moves = []

    def add(i, j):
        matrix[j] ^= matrix[i]
        moves.append(f"CX q{11 + i} q{11 + j}")

    for i in range(35):
        if not (matrix[i] >> i & 1):
            pivot = next((j for j in range(i + 1, 35) if matrix[j] >> i & 1), None)
            if pivot is None:
                raise ValueError("Dependent output chart in witness")
            for a, b in [(i, pivot), (pivot, i), (i, pivot)]:
                add(a, b)
        for j in range(35):
            if j != i and (matrix[j] >> i & 1):
                add(i, j)
    return moves


def build(archive, witness, dest):
    import kickmix

    with zipfile.ZipFile(archive) as bundle:
        blob = bundle.read("dfthcsos/submission.npz")
        with np.load(io.BytesIO(blob), allow_pickle=False) as data:
            params = dict(data)
        ref = kickmix.Circuit.from_file(
            io.BytesIO(bundle.read("dfthcsos/angle_k_0.kmb")), "kmb"
        )
        stream = io.BytesIO()
        ref.to_file(stream, "kmx")
        header = [
            line
            for line in stream.getvalue().decode().splitlines()
            if line.startswith(("REGISTER ", "APPEND_TO_REGISTER "))
        ]
    with np.load(witness, allow_pickle=False) as data:
        if hashlib.sha256(blob).hexdigest() != str(data["parent_parameter_hash"]):
            raise ValueError("Incorrect parent for the rank witness")
        w = params["angle_words"].astype(int) ^ data["word_changes"].astype(int)
        charts = data["charts"].copy()
        annihilators = data["annihilators"].copy()
    chosen, distance = minimum_writes(
        params["angle_words"].astype(int), params["tree_edges"], w
    )
    if distance or not np.array_equal(chosen, w):
        raise ValueError("The candidate is outside the exact physical projector fibre")

    delta = w.reshape(len(w), 15, 5).copy()
    delta[:, 1:] ^= delta[:, :-1].copy()
    for k, observation, low_mask in annihilators:
        if int(low_mask).bit_count() % 2:
            raise ValueError("A bank-interaction annihilator must have even weight")
        planes = [
            delta[:, k, j // 7] >> (j % 7) & 1
            for j in range(35)
            if int(observation) >> j & 1
        ]
        values = np.bitwise_xor.reduce(planes).reshape(-1)
        low = [i for i in range(16) if int(low_mask) >> i & 1]
        banks = np.arange((len(w) - 1 - max(low)) // 16 + 1)
        parity = np.bitwise_xor.reduce(values[16 * banks[:, None] + low], axis=1)
        if not np.all(parity == parity[0]):
            raise ValueError("The claimed address-plane rank relation fails")

    dest.mkdir(parents=True, exist_ok=False)
    params["angle_words"] = w
    np.savez(dest / "submission.npz", **params)
    paid = []
    independent_lower_bounds = []
    for k, chart in enumerate(charts):
        bits = np.stack(
            [delta[:, k, j] >> b & 1 for j in range(5) for b in range(7)], axis=1
        ).astype(np.uint8)
        mat = np.array(
            [[(int(v) >> j) & 1 for j in range(35)] for v in chart], dtype=np.uint8
        )
        transformed = (bits @ mat.T) & 1
        independent_lower_bounds.append(
            sum(plane_lower_bound(x) for x in transformed.T)
        )
        moves = change_basis(chart)
        mid = append_banked_correction(
            kickmix.Circuit("\n".join(header)), transformed, list(range(11, 46))
        )
        inside = [
            line
            for line in str(mid).splitlines()
            if not line.startswith(("REGISTER ", "APPEND_TO_REGISTER "))
        ]
        code = "\n".join(header + moves[::-1] + inside + moves)
        if not prove(code.encode(), np.arange(len(w)), [pack(col) for col in bits.T]):
            raise ValueError(f"Full XOR failure at batch {k}")
        program = kickmix.Circuit(code)
        program.to_file(str(dest / f"angle_k_{k}.kmb"), "kmb")
        paid.append(int(program.operation_statistics().num_toffoli_like))
    return {
        "exact_projective_mismatch": distance,
        "rank_relations": len(annihilators),
        "per_window_paid": paid,
        "total_paid": sum(paid),
        "output_product_lower_bound_in_fixed_chart": sum(independent_lower_bounds),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("portfolio", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument(
        "--witness", type=Path, default=Path(__file__).with_suffix(".npz")
    )
    args = parser.parse_args()
    print(json.dumps(build(args.portfolio, args.witness, args.destination), indent=2))
