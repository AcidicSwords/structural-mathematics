"""Compile exact within-dictionary address changes into the published V4 FeMoCo loaders."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import sys

import numpy as np

from compile_native_plane import controls


SOURCE_DIGEST = "0f0459976ff70d1080c3c2a7b22e565f599b8f9ebf698b2398776f44a71991ef"
# Each control is a tuple of address-bit indices followed by its affine constant.
PROFILES = {
    "affine608": (((4,), False),),
    "low306": (((1,), True), ((2, 3), True)),
    "bank320": (((5, 9), False), ((5, 7, 10), True)),
}


def address_map(size, forms):
    address = np.arange(size)
    predicate = np.ones(size, dtype=np.int64)
    for bits, constant in forms:
        control = np.full(size, int(constant))
        for bit in bits:
            control ^= (address >> bit) & 1
        predicate &= control
    permutation = address ^ predicate
    if (np.any(permutation >= size) or not np.array_equal(permutation[permutation], address)
            or not np.array_equal((permutation - 76) // 127, (address - 76) // 127)):
        raise ValueError("The map must permute the one-body block and each two-body group internally.")
    return permutation, predicate


def available_wires(registers, words, batch, packed):
    size = len(words)
    address = np.arange(size)
    current = words[:, 5 * batch:5 * batch + 5]
    previous = words[:, 5 * batch - 5:5 * batch] if batch else np.zeros_like(current)
    contexts = np.concatenate((previous, current))
    values = [0] * 128
    for bit, wire in enumerate(registers["selection"]):
        truth = packed((address >> bit) & 1)
        values[wire] = truth | (truth << size)
    for j in range(5):
        for bit, wire in enumerate(registers[f"word_{j}"]):
            values[wire] = packed((contexts[:, j] >> bit) & 1)
    return values


def update_wires(values, name, wires, domain):
    if name == "X":
        values[wires[0]] ^= domain
    elif name == "CX":
        control, target = wires
        values[target] ^= values[control]
    elif name == "CCX":
        a, b, target = wires
        values[target] ^= values[a] & values[b]
    elif name == "SWAP":
        a, b = wires
        values[a], values[b] = values[b], values[a]
    elif name == "HMR":
        values[wires[0]] = 0
    elif name not in {"Z", "CZ", "CCZ"}:
        raise ValueError(f"Unexpected V4 instruction {name}")


def direct_conversion(forms, selection):
    target = selection[0]
    if len(forms) == 1:
        indices, flip = forms[0]
        operations = [f"CX q{selection[i]} q{target}" for i in indices]
        return operations + ([f"X q{target}"] if flip else [])
    affine = [({selection[i] for i in bits}, flip) for bits, flip in forms]
    pre, a, b = controls(*affine)
    return pre + [f"CCX q{a} q{b} q{target}"] + pre[::-1]


def convert_loader(original, words, batch, predicate, forms):
    import kickmix as km
    from scan_reachable_linearizations import packed, parse, span_expression

    source = str(original)
    registers, operations = parse(source)
    selection = registers["selection"]
    target = selection[0]
    n = len(words)
    both = (1 << (2 * n)) - 1
    feature = packed(predicate)
    feature |= feature << n
    values = available_wires(registers, words, batch, packed)
    first = next(i for i, (_, _, args) in enumerate(operations) if target in args)
    last = max(i for i, (_, _, args) in enumerate(operations) if target in args)
    lines = source.splitlines()
    changes = []
    charged = 0
    for cut in range(len(operations) + 1):
        if cut in {first, last + 1}:
            position = operations[cut][0] if cut < len(operations) else len(lines)
            expression, _ = span_expression(values, feature, target, both)
            if expression is None:
                # The raw affine controls are available at the external interface.
                position = operations[0][0] if cut == first else len(lines)
                gates = direct_conversion(forms, selection)
                charged += sum(line.startswith("CCX ") for line in gates)
            else:
                gates = [f"CX q{i} q{target}" for i in range(len(values)) if expression >> i & 1]
                if expression >> len(values) & 1:
                    gates.append(f"X q{target}")
            changes.append((position, gates))
        if cut < len(operations):
            _, name, args = operations[cut]
            update_wires(values, name, args, both)
    for position, gates in reversed(sorted(changes, key=lambda change: change[0])):
        lines[position:position] = gates
    return km.Circuit("\n".join(lines)), charged


def build(data, source, destination, profile):
    if destination.exists():
        raise FileExistsError(destination)
    source_file = source / "submission.npz"
    if hashlib.sha256(source_file.read_bytes()).hexdigest() != SOURCE_DIGEST:
        raise ValueError("Expected the pinned Loose Goose V4 factorization.")
    sys.path[:0] = [
        str(data / "kickmix"), str(data / "verifiers"),
        str(Path(__file__).resolve().parents[1] / "structure_transport" / "chemistry"),
    ]
    from dfthcsos.example_submission.angle_k_reference_circuit import write_kmx_family
    from dfthcsos.scoreinfra.circuits import read_circuit_family, recover_words_from_circuits

    with np.load(source_file, allow_pickle=False) as archive:
        params = dict(archive)
    family = read_circuit_family(source)
    words = params["angle_words"]
    forms = PROFILES[profile]
    permutation, predicate = address_map(len(words), forms)
    local_rows = ((permutation[76:] - 76) % 127).reshape(9, 127)
    group = np.arange(9)[:, None]
    for key in ("W", "U"):
        params[key] = params[key][group, local_rows]
    params["angle_words"] = words[permutation]
    compiled = [convert_loader(c, words, k, predicate, forms) for k, c in enumerate(family)]
    circuits, extra = zip(*compiled)
    recovered, _, total = recover_words_from_circuits(
        circuits, num_vectors=len(words), num_angles=75, shots_per_address=2, seed=3516799)
    if not np.array_equal(recovered, params["angle_words"]) or total != 2 * (3304 + sum(extra)):
        raise ValueError("The emitted circuits disagree with the expected words or gate counts.")
    destination.mkdir(parents=True)
    np.savez_compressed(destination / "submission.npz", **params)
    write_kmx_family(circuits, destination, format="kmb", overwrite=False)
    return {
        "profile": profile, "moved_rows": int(np.count_nonzero(predicate)),
        "moved_one_body": int(np.count_nonzero(predicate[:76])),
        "per_batch_extra_forward_toffolis": list(extra), "total_forward_toffolis": total / 2,
    }


if __name__ == "__main__":
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True, help="Organizer directory with kickmix and verifiers")
    parser.add_argument("--profile", choices=tuple(PROFILES), required=True)
    parser.add_argument("source", type=Path, help="V4 dfthcsos directory with submission.npz and 15 KMBs")
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    print(json.dumps(build(args.data, args.source, args.destination, args.profile), indent=2))
