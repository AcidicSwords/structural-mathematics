"""Certify the minimum FeMoCo rotation precision and price the complete pair circuit at higher widths."""
import argparse
import json
from pathlib import Path

import numpy as np

from coarse_basis import pair_dictionary
from compile_pair_basis import build, pair_blocks
from rank_bounds import inputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("source", type=Path, help="Pinned public FeMoCo parameters")
    args = parser.parse_args()
    model, target, _ = inputs(args.data.resolve(), args.source.resolve())
    from dfthcsos.example_submission.angle_k_reference_circuit import batch_deltas
    from dfthcsos.verify import heuristic_costs

    n = model.num_orbitals
    i, j = np.tril_indices(n)
    off = i != j
    off_block = target[np.ix_(off, off)]
    fixed_target = target.copy()
    fixed_target[np.ix_(~off, ~off)] = 0
    # The complete pair dictionary depends only on its indices. A zero factor obtains its word table.
    _, _, words, _ = pair_dictionary(np.zeros((len(i), 1)), i, j, np.where(off, np.sqrt(2), 1), 3)
    perm, shapes = pair_blocks(n)
    words = words[perm]
    select = (len(words) - 1).bit_length()
    base_wires = 2 * select - 1
    counts = {}
    for batch in range(1, (128 - base_wires) // 3 + 1):
        counts[batch] = sum(build(delta, shapes, 3).operation_statistics().num_toffoli_like
                            for delta in batch_deltas(words, batch))
    options = []
    for bits in range(3, 64):
        state = heuristic_costs(n, 1, len(i), 320, bits)
        for batch, forward in counts.items():
            if base_wires + bits * batch > 128:
                continue
            qubits = state["persistent_qubits"] + bits * batch + max(select - 1, state["temporary_qubits"])
            toffolis = state["toffoli"] + 2 * forward
            options.append({"bits": bits, "batch": batch, "forward": forward,
                            "qubits": qubits, "toffolis": toffolis, "qubit_toffoli_product": qubits * toffolis})
    print(json.dumps({
        "orbitals": n, "off_diagonal_pair_coordinates": int(off.sum()),
        "two_bit_off_off_error_floor": float(np.linalg.norm(off_block)),
        "two_bit_max_immutable_entry": float(np.max(np.abs(off_block))),
        "two_bit_floor_with_baseline_shift": float(np.linalg.norm(fixed_target)),
        "pair_basis": {"groups": 1, "atoms": len(i), "copies": 320},
        "word_function_widths": [3, 63], "maximum_batch": max(counts),
        "options_within_this_compiler_workspace": len(options),
        "best_per_width": [min((v for v in options if v["bits"] == bit),
                               key=lambda v: v["qubit_toffoli_product"]) for bit in range(3, 64)],
        "overall": min(options, key=lambda v: v["qubit_toffoli_product"])
    }, indent=2))


if __name__ == "__main__":
    main()
