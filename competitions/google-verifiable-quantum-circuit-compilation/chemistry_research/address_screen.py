"""Check exact permutation and native product restrictions on the V4 FeMoCo lookup tables."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import sys

import numpy as np

from address_relabel import SOURCE_DIGEST, update_wires

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "structure_transport" / "chemistry"))
from scan_reachable_linearizations import canonical, packed, parse


class XorSpace:
    """Column elimination over GF(2), recording both representations and dependencies."""

    def __init__(self, columns):
        self.rows = {}
        self.kernel = []
        for j, value in enumerate(columns):
            combination = 1 << j
            while value and value.bit_length() in self.rows:
                row, label = self.rows[value.bit_length()]
                value ^= row
                combination ^= label
            if value:
                self.rows[value.bit_length()] = value, combination
            else:
                self.kernel.append(combination)
        self.descending = sorted(self.rows, reverse=True)

    def reduce(self, value):
        label = 0
        for pivot in self.descending:
            if value >> (pivot - 1) & 1:
                row, coefficient = self.rows[pivot]
                value ^= row
                label ^= coefficient
        return value, label


def combination(mask, columns):
    result = 0
    while mask:
        bit = mask & -mask
        mask ^= bit
        result ^= columns[bit.bit_length() - 1]
    return result


def restrict_kernel(live, constraints):
    projected = [combination(value, constraints) for value in live]
    return [combination(value, live) for value in XorSpace(projected).kernel]


def flatten_words(values):
    return sum(int(value) << (35 * i) for i, value in enumerate(values))


def single_output_plane(value, size):
    raw = np.frombuffer(value.to_bytes((size + 7) // 8, "little"), dtype=np.uint8)
    return np.unpackbits(raw, bitorder="little")[:1216].reshape(76, 16)


def bridge_refit(registers, operations, previous, current, free, paid, masks, output_gates, ordinary):
    """Enumerate all 16 values of each special-column codeword on each of 76 full banks."""
    n = len(previous)
    rows = np.arange(n)
    first_word = output_gates.index(True)
    owners = {}
    for i in range(first_word - 8, first_word):
        values = single_output_plane(paid[i], n)
        columns = np.flatnonzero(values.any(axis=0)).tolist()
        if len(columns) != 1:
            raise ValueError("Expected each of eight V4 bridge wires to select one column.")
        owners.setdefault(columns[0], []).append(i)
    if len(owners) != 2 or any(len(group) != 4 for group in owners.values()):
        raise ValueError("Expected two four-bit V4 bridge codewords.")

    regular = np.isin(rows % 16, ordinary)
    regular_bits = packed(regular)
    fixed = free + paid[:first_word - 8]
    regular_space = XorSpace([value & regular_bits for value in fixed])
    special = rows[~regular]
    trials = np.tile(special, 16)
    code = np.repeat(np.arange(16), len(special))
    domain = (1 << len(trials)) - 1
    values = [0] * 128
    output_dependencies = [0] * 128
    for bit, wire in enumerate(registers["selection"]):
        values[wire] = packed((trials >> bit) & 1)
    for j in range(5):
        for bit, wire in enumerate(registers[f"word_{j}"]):
            values[wire] = packed((previous[trials, j] >> bit) & 1)
    products = []
    for _, name, args in operations:
        if name == "CCX":
            a, b, target = args
            i = len(products)
            if output_dependencies[a] or output_dependencies[b]:
                raise ValueError("An earlier output product feeds a later nonlinear control.")
            product = values[a] & values[b]
            for col, gates in owners.items():
                if i in gates:
                    if values[target]:
                        raise ValueError("The bridge workspace must start clean.")
                    product = packed((trials % 16 == col) & ((code >> gates.index(i)) & 1))
            if output_gates[i]:
                output_dependencies[target] ^= 1 << i
            values[target] ^= product
            products.append(product)
        else:
            update_wires(values, name, args, domain)
            if name in {"CX", "SWAP", "HMR"}:
                update_wires(output_dependencies, name, args, 0)

    def unpack(value, size):
        encoded = np.frombuffer(value.to_bytes((size + 7) // 8, "little"), dtype=np.uint8)
        return np.unpackbits(encoded, bitorder="little")[:size]

    actual = np.zeros(len(trials), dtype=np.uint64)
    for j in range(5):
        for bit, wire in enumerate(registers[f"word_{j}"]):
            actual |= unpack(values[wire], len(trials)).astype(np.uint64) << (7 * j + bit)
    expected = np.sum(current[trials].astype(np.uint64) << (7 * np.arange(5, dtype=np.uint64)), axis=1)
    difference = (actual ^ expected).reshape(16, -1)

    def offsets(residual, column):
        by_bank = residual[:, special % 16 == column].T
        allowed = set(by_bank[0].tolist())
        for bank in by_bank[1:]:
            allowed.intersection_update(bank.tolist())
        return {int(offset): int(np.count_nonzero((by_bank == offset).sum(axis=1) != 1))
                for offset in allowed}

    for col in owners:
        if offsets(difference, col) != {0: 0}:
            raise ValueError("The V4 bridge codes or their free column offsets have changed.")
    candidates = []
    winners = []
    for i, is_output in enumerate(output_gates):
        if not is_output:
            continue
        residual, label = regular_space.reduce(paid[i] & regular_bits)
        if residual:
            continue
        candidates.append(i)
        affine = unpack(combination(label, fixed), n)[trials]
        changed = (unpack(products[i], len(trials)) ^ affine).reshape(16, -1)
        residual_words = difference ^ (changed.astype(np.uint64) * np.uint64(masks[i]))
        if all(offsets(residual_words, col) for col in owners):
            winners.append(i)
    return dict(special_columns=sorted(owners),uniquely_forced_bank_column_codes=len(special),
                deletion_candidates_on_ordinary_columns=candidates, exact_deletions=winners)


def trace_loader(words, batch, text):
    registers, operations = parse(text)
    n = len(words)
    one = (1 << n) - 1
    both = (1 << (2 * n)) - 1
    address = np.arange(n)
    current = words[:, 5 * batch:5 * batch + 5]
    previous = words[:, 5 * batch - 5:5 * batch] if batch else np.zeros_like(current)
    initial = np.concatenate((previous, current))
    expected = np.concatenate((current, previous))
    values = [0] * 128
    symbolic = [0] * 128
    free = [one]
    for i, wire in enumerate(registers["selection"]):
        value = packed((address >> i) & 1)
        values[wire] = value | (value << n)
        free.append(value)
    word_wires = [wire for i in range(5) for wire in registers[f"word_{i}"]]
    for j in range(5):
        for i, wire in enumerate(registers[f"word_{j}"]):
            values[wire] = packed((initial[:, j] >> i) & 1)
        a = ((previous[:, j] >> 5) ^ (previous[:, j] >> 6)) & 1
        b = ((current[:, j] >> 5) ^ (current[:, j] >> 6)) & 1
        if np.array_equal(a, b):
            free.append(packed(a))

    controls, paid, output_gates = [], [], []
    for _, name, args in operations:
        if name == "CCX":
            a, b, t = args
            product = values[a] & values[b]
            if (product & one) != product >> n:
                raise ValueError("A V4 product differs on the two promised directions.")
            symbolic[t] ^= 1 << len(paid)
            controls.append((values[a] & one, values[b] & one))
            paid.append(product & one)
            output_gates.append(t in word_wires)
        elif name in {"CX", "SWAP", "HMR"}:
            update_wires(symbolic, name, args, 0)
        update_wires(values, name, args, both)
    for i, wire in enumerate(word_wires):
        if values[wire] != packed((expected[:, i // 7] >> (i % 7)) & 1):
            raise ValueError("The circuit disagrees with an outgoing word on a promised context.")

    features = XorSpace(free + paid)
    if features.kernel:
        raise ValueError("The expected independent V4 features changed.")
    delta = current ^ previous
    for j in range(35):
        if features.reduce(packed((delta[:, j // 7] >> (j % 7)) & 1))[0]:
            raise ValueError("A transition plane falls outside the traced feature space.")
    delta = np.sum(delta.astype(np.uint64) << (7 * np.arange(5, dtype=np.uint64)), axis=1).tolist()
    masks = [sum(((symbolic[q] >> i) & 1) << j for j, q in enumerate(word_wires))
             for i in range(len(paid))]
    terms = []
    for i, mask in enumerate(masks):
        if mask:
            terms.append((i, mask, *(single_output_plane(v, n) for v in controls[i])))

    # On a class of ordinary columns, each product operand is a bank XOR a column function.
    signatures = {}
    for col in range(16):
        sig = tuple(packed(value[:, col] ^ value[0, col])
                    for _, _, left, right in terms for value in (left, right))
        signatures.setdefault(sig, []).append(col)
    ordinary = max(signatures.values(), key=len)
    templates = []
    for _, mask, left, right in terms:
        for value in (left, right):
            low = value[0, ordinary[1:]] ^ value[0, ordinary[0]]
            templates.append(flatten_words([mask if v else 0 for v in low]))
    mixed = XorSpace(templates)
    coefficients = []
    for bank in range(76):
        def word(col):
            return delta[16 * bank + col] ^ delta[col]
        residual, label = mixed.reduce(flatten_words([word(c) ^ word(ordinary[0]) for c in ordinary[1:]]))
        if residual:
            raise ValueError("A native transition fails its own low-template restriction.")
        coefficients.append(label)
    dropped = Counter()
    for j, (i, _, _, _) in enumerate(terms):
        if output_gates[i]:
            possible = XorSpace([(v >> (2 * j)) & 3 for v in mixed.kernel])
            ranks = [possible.reduce((v >> (2 * j)) & 3)[0] for v in coefficients]
            dropped[len(XorSpace(ranks).rows)] += 1
    bridges = (bridge_refit(registers, operations, previous, current, free, paid, masks,
                            output_gates, ordinary) if len(ordinary) == 14 else None)
    return dict(features=features, products=len(paid), delta=delta, ordinary=ordinary,
                templates=templates, mixed=mixed, deletion_histogram=dict(sorted(dropped.items())),
                bridges=bridges, boot_features=(free + paid if batch == 0 else None))


def pairs_by_rule(rule, value, count):
    for i in range(76, count):
        group, atom = divmod(i - 76, 127)
        if rule == "within_group_xor":
            other = atom ^ value
            if other >= 127:
                continue
            j = 76 + 127 * group + other
        elif rule == "within_group_reflection":
            j = 76 + 127 * group + (value - atom) % 127
        else:
            j = i ^ value
            if not (76 <= j < count and (j - 76) // 127 == group):
                continue
        if i < j:
            yield i, j


def independent_swaps(batches, size):
    # The first five LSB planes already rule out every member of every tested family.
    syndromes = [[batch["features"].reduce(1 << i)[0] for i in range(size)] for batch in batches]
    results = {}
    for rule in ("within_group_xor", "within_group_reflection", "raw_xor"):
        values = range(127) if rule == "within_group_reflection" else range(1, 128)
        nonzero, largest, longest = 0, 0, 0
        for value in values:
            pairs = list(pairs_by_rule(rule, value, size))
            largest = max(largest, len(pairs))
            live = [1 << j for j in range(len(pairs))]
            for k, batch in enumerate(batches):
                columns = []
                for i, j in pairs:
                    difference = batch["delta"][i] ^ batch["delta"][j]
                    syndrome = syndromes[k][i] ^ syndromes[k][j]
                    columns.append(sum(syndrome << (size * b) for b in range(5)
                                       if (difference >> (7 * b)) & 1))
                live = restrict_kernel(live, columns)
                if not live:
                    longest = max(longest, k + 1)
                    break
            nonzero += bool(live)
        results[rule] = dict(pairings=127, maximum_pairs=largest,
                             nonzero_kernels=nonzero, batches_sufficient=longest)
    return results


def group_permutations(first, size):
    delta = np.asarray(first["delta"][76:], dtype=np.uint64).reshape(9, 127)
    columns = []
    for i in range(8):
        for j in range(8):
            change = delta[j] ^ delta[8]
            column = 0
            for bit in range(35):
                atoms = packed((change >> bit) & 1)
                effect = (atoms << (76 + 127 * i)) | (atoms << (76 + 127 * 8))
                residual, _ = first["features"].reduce(effect)
                column |= residual << (size * bit)
            columns.append(column)
    return len(XorSpace(columns).kernel)


def legal_bank_permutations(batches, size):
    counts = Counter()
    for bank in range((size + 15) // 16):
        segments = {}
        for low in range(16):
            address = 16 * bank + low
            if 76 <= address < size:
                segments.setdefault((address - 76) // 127, []).append(low)
        cells = [(i, j, seg[-1]) for seg in segments.values() for i in seg[:-1] for j in seg[:-1]]
        live = [1 << j for j in range(len(cells))]
        for k in (2, 3, 4, 6, 8, 9, 10, 12, 13, 14, 0, 1, 5, 7, 11):
            if not live:
                break
            batch = batches[k]
            ordinary = batch["ordinary"]
            good = [i for i in ordinary if 16 * bank + i < size]
            if len(good) < 2 or ordinary[0] not in good:
                continue
            space = batch["mixed"]
            if good != ordinary:
                offsets = [35 * (ordinary.index(i) - 1) for i in good[1:]]
                mask = (1 << 35) - 1
                space = XorSpace([flatten_words([(v >> off) & mask for off in offsets])
                                  for v in batch["templates"]])
            columns = []
            for i, j, pivot in cells:
                difference = batch["delta"][16 * bank + j] ^ batch["delta"][16 * bank + pivot]
                first = good[0] in (i, pivot)
                flattened = flatten_words([difference if first ^ (c in (i, pivot)) else 0
                                           for c in good[1:]])
                columns.append(space.reduce(flattened)[0])
            live = restrict_kernel(live, columns)
        if not live:
            counts["zero_kernel"] += 1
        elif len(cells) == 225 and len(live) == 15 and all(
                all(((v >> (15 * i)) & 32767) == (v & 32767) for i in range(15)) for v in live):
            counts["only_constant_row_changes"] += 1
        else:
            raise ValueError(f"Unexpected surviving permutation-matrix subspace at bank {bank}.")
    return dict(counts)


def nullspace_from_rows(rows, variables):
    columns = [sum(((int(row) >> j) & 1) << i for i, row in enumerate(rows)) for j in range(variables)]
    return XorSpace(columns).kernel


def boot_sign_schedule(words, edges, features):
    """Test MSB-only row signs, with independent choices on exactly zero orbital subtrees."""
    regular = (2, 3, 4, 6, 8, 9, 10, 12, 13, 14)
    size = len(words)
    nonzero = np.zeros((size, 76), dtype=bool)
    nonzero[:, 0] = True
    for k, (parent, child) in enumerate(edges):
        alive = nonzero[:, parent].copy()
        angle = words[:, k] % 64
        nonzero[:, parent] = alive & (angle != 32)
        nonzero[:, child] = alive & (angle != 0)
    source_cache = ((words[:, :5] >> 5) ^ (words[:, :5] >> 6)) & 1
    target = source_cache @ (1 << np.arange(5))
    deletions = ((243,), (244,), (243, 244))
    feature_rows = {}
    for drop in deletions:
        # The first 12 features are affine inputs. Gate indices begin at zero.
        kept = [truth for i, truth in enumerate(features) if i - 12 not in drop]
        feature_rows[drop] = (len(kept), [
            sum(((value >> address) & 1) << j for j, value in enumerate(kept))
            for address in range(size)])

    def contradiction(constraints, drop):
        count, rows = feature_rows[drop]
        pivots = {}
        for address, restriction in enumerate(constraints):
            for test in restriction:
                rhs = (int(target[address]) & test).bit_count() & 1
                row = sum(rows[address] << (count * j) for j in range(5) if test >> j & 1)
                while row and row.bit_length() in pivots:
                    row_value, row_rhs = pivots[row.bit_length()]
                    row ^= row_value
                    rhs ^= row_rhs
                if row:
                    pivots[row.bit_length()] = row, rhs
                elif rhs:
                    return address
        return None

    profiles = []
    for freed in (None, *regular):
        # Unchanged regular cache changes identify the five sign flags in adjacent batches.
        classes = [0]
        for batch in range(1, 15):
            classes.append(classes[-1] + int(batch not in regular or batch == freed))
        variables = 5 * (classes[-1] + 1)
        leaf_masks = [0] * 76
        for k, (parent, child) in enumerate(edges):
            mask = leaf_masks[parent] ^ (1 << (5 * classes[k // 5] + k % 5))
            leaf_masks[parent] = leaf_masks[child] = mask
        constraints = []
        frozen = [0, 0]
        for alive in nonzero:
            leaves = np.flatnonzero(alive)
            equations = [leaf_masks[q] ^ leaf_masks[leaves[0]] for q in leaves[1:]]
            boot = [value & 31 for value in nullspace_from_rows(equations, variables)]
            constraints.append(nullspace_from_rows(boot, 5))
            for i, slot in enumerate((3, 4)):
                frozen[i] += int(all(not (v >> slot & 1) for v in boot))
        profiles.append(dict(
            unrestricted_regular_boundary=freed, frozen_boot_rows_by_slot=frozen,
            first_inconsistent_address={
                "+".join(map(str, drop)): contradiction(constraints, drop) for drop in deletions}))
    return dict(minimum_nonzero_leaves=int(nonzero.sum(axis=1).min()),
                mean_nonzero_leaves=float(nonzero.sum(axis=1).mean()), schedules=profiles)


def report(source, kmx, data):
    import hashlib

    archive = source / "submission.npz"
    if hashlib.sha256(archive.read_bytes()).hexdigest() != SOURCE_DIGEST:
        raise ValueError("Expected the pinned V4 factorization.")
    if data is not None:
        sys.path.insert(0, str(data / "kickmix"))
    with np.load(archive, allow_pickle=False) as values:
        words = values["angle_words"]
        edges = values["tree_edges"]
    batches = []
    for k in range(15):
        text = (kmx / f"angle_k_{k}.kmx").read_text() if kmx else canonical(source / f"angle_k_{k}.kmb")
        batches.append(trace_loader(words, k, text))
    size = len(words)
    return {
        "source_sha256": SOURCE_DIGEST,
        "batches": [dict(batch=k, paid=b["products"], native_feature_rank=len(b["features"].rows),
                         ordinary_columns=b["ordinary"], mixed_template_rank=len(b["mixed"].rows),
                         output_product_residual_ranks=b["deletion_histogram"], bridge_refit=b["bridges"])
                    for k, b in enumerate(batches)],
        "independent_within_group_swaps": independent_swaps(batches, size),
        "group_permutation_matrix_kernel_dimension_after_first_batch": group_permutations(batches[0], size),
        "within_bank_permutations_at_fixed_one_body": legal_bank_permutations(batches, size),
        "boot_cache_sign_schedules": boot_sign_schedule(words, edges, batches[0]["boot_features"]),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--kmx", type=Path, help="Canonical KMX exports of the same 15 V4 files")
    parser.add_argument("--data", type=Path, help="Organizer directory when reading KMBs directly")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    output = json.dumps(report(args.source, args.kmx, args.data), indent=2)
    if args.output:
        args.output.write_text(output + "\n")
    else:
        print(output)
