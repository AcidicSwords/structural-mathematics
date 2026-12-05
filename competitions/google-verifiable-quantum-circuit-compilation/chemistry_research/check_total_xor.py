"""Audit Eq. (72) on all target words, valid addresses and HMR outcomes for a fixed value schedule."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import zipfile

import numpy as np

from native_product_rank import native_ops, pack, simulate


def add(left, right):
    answer = left.copy()
    for monomial, support in right.items():
        merged = answer.get(monomial, 0) ^ support
        if merged:
            answer[monomial] = merged
        else:
            answer.pop(monomial, None)
    return answer


def multiply(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            index = a | b
            value = result.get(index, 0) ^ (x & y)
            if value:
                result[index] = value
            else:
                result.pop(index, None)
    return result


def prove(kmx, addresses, delta):
    # A mask indexes a square-free monomial in 35 target variables. Each GF(2)
    # coefficient is the full truth column over valid addresses, packed as an int.
    all_addresses = (1 << len(addresses)) - 1
    selection = [{0: pack((addresses >> j) & 1)} for j in range(11)]
    target = [{1 << j: all_addresses} for j in range(35)]
    wires = selection + target + [{} for _ in range(82)]
    phase = {}
    max_id = -1
    for line in kmx.decode().splitlines():
        op, *args = line.split()
        if op in {"REGISTER", "APPEND_TO_REGISTER"}:
            continue
        qs = [int(x[1:]) for x in args if x.startswith("q")]
        max_id = max(max_id, *qs) if qs else max_id
        if max_id >= 128:
            raise ValueError(f"Wire {max_id} exceeds the organizer cap")
        b = next((int(x[1:]) for x in args if x.startswith("b")), None)
        if op in {"X", "CX", "CCX"}:
            if b is not None:
                raise ValueError(
                    "A measurement-conditioned value update requires another analysis"
                )
            change = {0: all_addresses}
            for j in qs[:-1]:
                change = multiply(change, wires[j])
            wires[qs[-1]] = add(wires[qs[-1]], change)
        elif op == "HMR":
            if b is None or phase.get(b):
                raise ValueError("An erased measurement transcript has residual phase")
            phase[b] = wires[qs[0]]
            wires[qs[0]] = {}
        elif op in {"NEG", "Z", "CZ", "CCZ"}:
            term = {0: all_addresses}
            for j in qs:
                term = multiply(term, wires[j])
            phase[b] = add(phase.get(b, {}), term)
        else:
            raise ValueError(f"Unsupported gate {op}")
    if wires[:11] != selection or any(wires[46:]) or any(phase.values()):
        raise ValueError("Address, workspace or phase identity failed")
    return all(
        wires[11 + j] == add(target[j], {0: x} if x else {})
        for j, x in enumerate(delta)
    )


def members(path):
    if path.is_dir():
        return {
            p.name: p.read_bytes()
            for p in path.iterdir()
            if p.suffix in {".kmb", ".npz"}
        }
    with zipfile.ZipFile(path) as z:
        return {
            Path(x).name: z.read(x)
            for x in z.namelist()
            if x.startswith("dfthcsos/") and x.endswith((".kmb", ".npz"))
        }


def evaluate(source, candidate):
    import kickmix
    from dfthcsos.scoreinfra.circuits import register_layout

    def circuit(blob):
        obj = kickmix.Circuit.from_file(io.BytesIO(blob), "kmb")
        stream = io.BytesIO()
        obj.to_file(stream, format="kmx")
        return obj, stream.getvalue()

    def native_read(obj, address, z):
        layout = register_layout([obj])
        sim = kickmix.Simulator(
            batch_size=64, debug_print=False, seed=391221, counting_operations=True
        )
        sim.use_same_registers_as(obj)

        def write(w, val):
            bits = np.array([(val >> i) & 1 for i in range(len(w))], dtype=bool)
            sim.write_across_shots(w, np.tile(bits[:, None], (1, 64)))

        write(layout.selection, address)
        for j, w in enumerate(layout.words):
            write(w, z >> (j * 7))
        sim.do(obj)
        out = 0
        for j, w in enumerate(layout.words):
            values = sim.read_across_shots(w)
            if not np.all(values == values[:, :1]):
                raise ValueError("Native measurement changed a word between shots")
            out += sum(int(values[i, 0]) << (7 * j + i) for i in range(len(w)))
        return out

    original = members(source)
    tested = members(candidate)
    if original["submission.npz"] != tested["submission.npz"]:
        raise ValueError("Expected the identical physical parameters")
    with np.load(io.BytesIO(original["submission.npz"]), allow_pickle=False) as model:
        r, b, _ = model["W"].shape
        addresses = np.arange(model["U"].shape[-1] + r * b)
    prior = [0] * 35
    results = []
    sample = None
    total = 0
    for k in range(15):
        name = f"angle_k_{k}.kmb"
        _, old = circuit(original[name])
        current, _, _ = simulate(native_ops(old), addresses, prior, 11, 128)
        delta = [x ^ y for x, y in zip(current, prior)]
        prior = current
        obj, code = circuit(tested[name])
        result = prove(code, addresses, delta)
        results.append(result)
        if k == 1:
            sample = dict(
                batch=1,
                address=3,
                target=0,
                measured=native_read(obj, 3, 0),
                required=sum(((x >> 3) & 1) << j for j, x in enumerate(delta)),
                shots=64,
            )
        total += int(obj.operation_statistics().num_toffoli_like)
    return {
        "addresses": len(addresses),
        "target_bits": 35,
        "all_target_value_workspace_phase_pass": results,
        "static_toffolis_per_pass": total,
        "native_sample": sample,
        "parameter_sha256": hashlib.sha256(tested["submission.npz"]).hexdigest(),
        "kmb_sha256": [
            hashlib.sha256(tested[f"angle_k_{k}.kmb"]).hexdigest() for k in range(15)
        ],
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("candidate", type=Path)
    args = p.parse_args()
    print(json.dumps(evaluate(args.source, args.candidate), indent=2))
