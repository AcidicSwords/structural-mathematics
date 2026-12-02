"""Bind projective word freedom to paid address products in the actual chemistry family."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

import numpy as np

from projective_words import plant, split_tree

sys.path.append(str(Path(__file__).resolve().parents[1] / "structure_transport/chemistry"))
from scan_reachable_linearizations import packed, parse


def file_digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def table_digest(values):
    return hashlib.sha256(np.asarray(values, dtype="<i8").tobytes()).hexdigest()


def selected_products(circuit, words, batch):
    """Find five address-only CCX products on both incoming word contexts."""
    regs, ops = parse(str(circuit))
    n = len(words)
    addresses = np.tile(np.arange(n), 2)
    mask = (1 << n) - 1
    full = (1 << (2 * n)) - 1
    vals = [0] * circuit.num_qubits
    for bit, q in enumerate(regs["selection"]):
        vals[q] = packed((addresses >> bit) & 1)
    before, after = (words[:, 5*k:5*k+5] for k in (batch-1, batch))
    inputs = np.vstack((before, after))
    for slot in range(5):
        for bit, q in enumerate(regs[f"word_{slot}"]):
            vals[q] = packed((inputs[:, slot] >> bit) & 1)

    basis = {}
    def add(v):
        while v:
            pivot = v.bit_length()
            if pivot not in basis:
                basis[pivot] = v
                return True
            v ^= basis[pivot]
        return False

    add(mask)
    for q in regs["selection"]:
        add(vals[q] & mask)
    products, lines = [], []
    for line, gate, qs in ops:
        if gate == "X":
            vals[qs[0]] ^= full
        elif gate == "CX":
            vals[qs[1]] ^= vals[qs[0]]
        elif gate == "CCX":
            a, b, dest = qs
            product = vals[a] & vals[b]
            lo = product & mask
            if lo == product >> n and n // 12 < lo.bit_count() < 11 * n // 12 and add(lo):
                bits = np.frombuffer(lo.to_bytes((n+7)//8, "little"), dtype=np.uint8)
                products.append(np.unpackbits(bits, bitorder="little")[:n])
                lines.append(line+1)
                if len(products) == 5:
                    return np.array(products).T, lines
            vals[dest] ^= product
        elif gate == "SWAP":
            a, b = qs
            vals[a], vals[b] = vals[b], vals[a]
        elif gate == "HMR":
            vals[qs[0]] = 0
        elif gate not in {"Z", "CZ", "CCZ"}:
            raise ValueError(gate)
    raise ValueError(f"Five eligible independent CCX products unavailable in batch {batch}")


def analyze(directory, output, save_words=None, build_control=None):
    from dfthcsos import verify
    from dfthcsos.scoreinfra import circuits as sc
    from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors

    archive = directory / "submission.npz"
    inputs = verify.load_inputs(archive)
    with np.load(archive) as z:
        edges = z["tree_edges"]
    cc = sc.read_circuit_family(directory)
    words, layout, costly = sc.recover_words_from_circuits(
        cc, num_vectors=inputs.num_vectors, num_angles=len(edges),
        seed=20261202, shots_per_address=64)
    if (layout.batch_size, layout.brot, len(cc)) != (5, 7, 15):
        raise ValueError("This experiment binds the 15 five-word loaders at seven bits")
    codes = np.arange(128)
    read_bit = ((codes >> 6) ^ (codes >> 5)) & 1
    desired = read_bit[words].copy()
    pairs = []
    for batch in range(1, len(cc), 2):
        values, lines = selected_products(cc[batch], words, batch)
        desired[:, 5*(batch-1):5*batch] = values
        desired[:, 5*batch:5*(batch+1)] = values
        pairs.append({"loader": batch, "ccx_text_lines_one_based": lines,
                      "boundary_batches": [batch-1, batch], "truth_table_sha256": table_digest(values)})
    new_words, minus = plant(words, edges, desired, read_bit)
    decode = lambda a: reconstruct_u_vectors(a / 64, edges)
    u, v = decode(words), decode(new_words)
    diff = float(np.max(np.abs(v - np.where(minus[:, None], -u, u))))
    if diff > 3e-14:
        raise ArithmeticError(f"Decoded vector changed at tolerance check: {diff}")
    source = verify.evaluate_words(inputs, words, edges, 7)
    new = verify.evaluate_words(inputs, new_words, edges, 7)
    if not verify.passes_accuracy(source) or not verify.passes_accuracy(new):
        raise ArithmeticError("The Hamiltonian accuracy checks must pass for both tables")
    ch = split_tree(edges)
    report = {"source_npz_sha256": file_digest(archive),
              "source_circuit_sha256": [file_digest(directory/f"angle_k_{i}.kmb") for i in range(len(cc))],
              "source_table_sha256": table_digest(words), "encoded_table_sha256": table_digest(new_words),
              "words": int(words.size), "input_rows": len(words), "bits": 7,
              "source_toffolis_both_passes": float(costly), "source_verified_shots": 64*len(words),
              "planted_pairs": pairs, "changed_words": int(np.sum(words != new_words)),
              "rows_with_sign_flip": int(minus.sum()), "integer_constraints_verified": int(words.size),
              "axial_source_words_with_zero_sine": int(np.sum(words % 64 == 0)),
              "branching_splits_with_two_internal_children": sum(x<len(ch) and y<len(ch) for x,y in ch),
              "max_abs_signed_vector_error": diff, "source_hamiltonian": source,
              "encoded_hamiltonian": new, "synthesized_loaders_for_encoded_table": False}
    if save_words:
        np.save(save_words, new_words)
    if build_control:
        from dfthcsos.example_submission.angle_k_reference_circuit import build_angle_k_family
        build_control.mkdir(parents=True, exist_ok=False)
        with np.load(archive) as z:
            params = dict(z)
        params["angle_words"] = new_words
        params["U"] = v[v.shape[1]:].reshape(params["U"].shape)
        np.savez(build_control / "submission.npz", **params)
        for index, circuit in enumerate(build_angle_k_family(new_words, 7, 5)):
            circuit.to_file(build_control / f"angle_k_{index}.kmb", format="kmb")
        report["synthesized_loaders_for_encoded_table"] = True
        report["encoded_loader_method"] = "organizer unary-iteration control"
    output.write_text(json.dumps(report, indent=2, default=lambda x: x.item()) + "\n", encoding="utf-8")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("chemistry", type=Path)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--save-words", type=Path)
    p.add_argument("--build-control", type=Path, help="Build a complete chemistry control using the host QROM generator")
    args = p.parse_args()
    analyze(args.chemistry, args.output, args.save_words, args.build_control)
