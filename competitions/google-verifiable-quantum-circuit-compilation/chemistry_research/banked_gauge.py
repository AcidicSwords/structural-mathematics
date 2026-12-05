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


def minimum_chart_prices(bits):
    """Bound independent scalar products over every invertible output chart."""
    size = len(bits)
    complete = size // 16
    cells = bits[: 16 * complete].reshape(complete, 16, 35)
    mixed = cells ^ cells[:, :1] ^ cells[:1] ^ cells[0, 0]
    free = []
    kernel = []
    pivots = {}
    for i, plane in enumerate(mixed.transpose(2, 0, 1)):
        vector = pack(plane.ravel())
        combination = 1 << i
        while vector:
            p = vector.bit_length()
            if p not in pivots:
                pivots[p] = (vector, combination)
                free.append(i)
                break
            row, origin = pivots[p]
            vector ^= row
            combination ^= origin
        if not vector:
            kernel.append(combination)

    def scalar(mask):
        return np.bitwise_xor.reduce([bits[:, i] for i in range(35) if mask >> i & 1])

    if any(plane_lower_bound(scalar(u)) for u in kernel):
        raise ValueError(
            "A complete-bank kernel representative has a partial-bank interaction"
        )

    # At low-direction d, row h is the output-coefficient vector M(h,:)·d.
    # Process every d; most of these small matrices have no nullspace.
    q = len(free)
    packed = np.sum(
        mixed[:, :, free].astype(np.uint64) << np.arange(q, dtype=np.uint64),
        axis=2,
        dtype=np.uint64,
    )
    tests = np.zeros((1 << 15, complete), dtype=np.uint64)
    for j in range(15):
        stride = 1 << j
        tests[stride : 2 * stride] = tests[:stride] ^ packed[:, j + 1]

    counts = {}
    for start in range(1, 1 << 15, 4096):
        batch = tests[start : start + 4096]
        ids = np.arange(len(batch))
        rows = np.zeros((len(batch), q), dtype=np.uint64)
        for j in reversed(range(q)):
            live = (batch & (1 << j)) != 0
            pivot = batch[ids, live.argmax(axis=1)]
            pivot[~live.any(axis=1)] = 0
            rows[:, j] = pivot
            batch ^= np.where(live, pivot[:, None], 0).astype(np.uint64)
        for t in np.flatnonzero((rows == 0).any(axis=1)):
            echelon = rows[t].tolist()
            members = [0]
            for j, row in enumerate(echelon):
                if row:
                    continue
                solution = 1 << j
                for i, equation in enumerate(echelon):
                    if (equation & solution).bit_count() & 1:
                        solution |= 1 << i
                members += [m ^ solution for m in members]
            for v in members[1:]:
                counts[v] = counts.get(v, 0) + 1

    # Every unseen nonzero image has rank 15 and hence scalar cost eight.
    # Singleton rows complete any basis of the cheaper images.
    candidates = [(0, 0, v) for v in kernel]
    for v, incidence in counts.items():
        if incidence & (incidence + 1):
            raise ValueError("Nonzero kernel-point count must have the form 2^d-1")
        rank = 15 - ((incidence + 1).bit_length() - 1)
        form = sum(1 << i for j, i in enumerate(free) if v >> j & 1)
        candidates.append(((rank + 1) // 2, plane_lower_bound(scalar(form)), form))
    candidates.extend(
        (8, 8, 1 << i) for j, i in enumerate(free) if 1 << j not in counts
    )

    def minimum_basis(index):
        chosen = {}
        price = 0
        for weight, form in sorted((row[index], row[2]) for row in candidates):
            while form:
                pivot = form.bit_length()
                if pivot not in chosen:
                    chosen[pivot] = form
                    price += weight
                    break
                form ^= chosen[pivot]
            if len(chosen) == 35:
                return price
        raise ValueError("Output candidates fail to span the word coordinates")

    return {
        "mixed_dimension": q,
        "deficient_nonzero_forms": len(counts),
        "complete_bank_lower": minimum_basis(0),
        "valid_address_upper": minimum_basis(1),
    }


def rank_audit(archive, witness):
    with zipfile.ZipFile(archive) as bundle:
        blob = bundle.read("dfthcsos/submission.npz")
    with np.load(io.BytesIO(blob), allow_pickle=False) as params:
        parent = params["angle_words"].astype(int)
    with np.load(witness, allow_pickle=False) as model:
        if hashlib.sha256(blob).hexdigest() != str(model["parent_parameter_hash"]):
            raise ValueError("Unrecognized parameter hash")
        fitted = parent ^ model["word_changes"]
    reports = {}
    for name, table in (("source", parent), ("fitted", fitted)):
        delta = table.reshape(len(table), 15, 5).copy()
        delta[:, 1:] ^= delta[:, :-1].copy()
        runs = []
        for k in range(15):
            bits = np.stack(
                [delta[:, k, j] >> b & 1 for j in range(5) for b in range(7)], axis=1
            ).astype(np.uint8)
            runs.append(minimum_chart_prices(bits))
        reports[name] = runs
    return reports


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
    parser.add_argument("destination", type=Path, nargs="?")
    parser.add_argument(
        "--rank-audit", action="store_true", help="Audit every independent output chart"
    )
    parser.add_argument(
        "--witness", type=Path, default=Path(__file__).with_suffix(".npz")
    )
    args = parser.parse_args()
    if args.rank_audit:
        result = rank_audit(args.portfolio, args.witness)
    elif args.destination:
        result = build(args.portfolio, args.witness, args.destination)
    else:
        parser.error("Supply a fresh component destination or --rank-audit")
    print(json.dumps(result, indent=2))
