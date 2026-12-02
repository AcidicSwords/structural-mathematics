"""Independent bounded review of the production Cartier phase primitives.

This uses a plain integer basis-state simulator, rather than Kickmix or the
compiler's affine-form certificate. It covers every pair of four-bit D forms,
every two-bit N form, both constants, and all six-bit basis states. It also
checks the interpolation infinity card by a separate root-product construction
and recounts the shifted exponent-weight-eleven indices. It is not a native
decoder replay, an arbitrary-mask compiler, or a new field-theorem proof.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path
import sys
import time


HERE = Path(__file__).resolve().parent
DQI = HERE.parent / "dqi"
sys.path.insert(0, str(DQI))
import cartier


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def plain_replay(lines, value):
    """Return the final six-bit classical word and accumulated binary phase."""
    phase = 0
    for line in lines:
        fields = line.split()
        operation = fields[0]
        wires = [int(token[1:]) for token in fields[1:]]
        if any(not 0 <= wire < 6 for wire in wires):
            raise AssertionError("The bounded primitive accessed a wire outside its six inputs")
        if operation == "CX":
            value ^= ((value >> wires[0]) & 1) << wires[1]
        elif operation == "X":
            value ^= 1 << wires[0]
        elif operation == "SWAP":
            if ((value >> wires[0]) ^ (value >> wires[1])) & 1:
                value ^= (1 << wires[0]) | (1 << wires[1])
        elif operation in {"Z", "CZ", "CCZ"}:
            phase ^= int(all((value >> wire) & 1 for wire in wires))
        else:
            raise ValueError(f"Unsupported operation in independent plain-bit replay: {operation}")
    return value, phase


def check():
    started = time.perf_counter()
    blocks = trajectories = 0
    for a_small, b, c, constant in itertools.product(range(4), range(16), range(16), range(2)):
        # The two N inputs occupy bits four and five; D occupies bits zero to
        # three. b and c may overlap, coincide, vanish, or be independent.
        a = a_small << 4
        lines = []
        cartier.cubic_phase(lines, a, b, c, constant)
        blocks += 1
        for original in range(64):
            value, actual_phase = plain_replay(lines, original)
            expected_phase = (
                ((original & a).bit_count() & 1)
                * ((original & b).bit_count() & 1)
                * (((original & c).bit_count() & 1) ^ constant)
            )
            if value != original or actual_phase != expected_phase:
                raise AssertionError({"a": a, "b": b, "c": c, "constant": constant,
                                      "input": original, "output": value,
                                      "phase": actual_phase, "expected_phase": expected_phase})
            trajectories += 1
    if (blocks, trajectories) != (2048, 131072):
        raise AssertionError("The retained bounded domain has changed")

    nodes, cards = cartier.interpolation_cards()
    # Q=X^34+sum node^34 L_node is the infinity cardinal. Independently
    # construct the monic polynomial with exactly these 34 distinct roots.
    infinity = [0] * 34 + [1]
    for node, card in zip(nodes, cards, strict=True):
        for i, coefficient in enumerate(card):
            infinity[i] ^= cartier.F.mul(cartier.F.power(node, 34), coefficient)
    if cartier.root_product(nodes) != infinity:
        raise AssertionError("The infinity cardinal is not the monic finite-node root product")
    if cartier.F.power(0, 0) != 1:
        raise AssertionError("The zero-node constant monomial convention changed")
    indices = {exponent + shift for exponent in range(4095) if exponent.bit_count() == 11
               for shift in range(35) if exponent + shift <= 4094}
    if len(indices) != 239:
        raise AssertionError("The shifted coefficient-index count changed")
    return {
        "status": "PASS_INDEPENDENT_BOUNDED_PHASE_BLOCK_REVIEW",
        "reviewed_cartier_sha256": sha(DQI / "cartier.py"),
        "reviewed_contract_readme_sha256": sha(DQI / "README.md"),
        "review_script_sha256": sha(Path(__file__)),
        "simulator": "Independent plain integer basis-state and phase propagation; no Kickmix",
        "D_input_bits": 4,
        "N_input_bits": 2,
        "D_covector_pairs": 16 * 16,
        "N_covectors": 4,
        "affine_constants": 2,
        "cubic_phase_blocks": blocks,
        "exact_basis_state_cases": trajectories,
        "phase_errors": 0,
        "input_restoration_errors": 0,
        "finite_plus_infinity_card_equals_monic_root_product": True,
        "finite_interpolation_nodes": len(nodes),
        "zero_to_zero_power_is_one": True,
        "shifted_exponent_weight_eleven_indices": len(indices),
        "scope": "Independent bounded compiler review: all four-bit D-covector overlaps, all two-bit N covectors, both affine constants, and all six-bit input assignments; one independent infinity-card identity and the 239-index recount. Not a full native replay, an arbitrary-mask circuit, a new field theorem or a score improvement.",
        "seconds": time.perf_counter() - started,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE / "phase_blocks_audit.json")
    args = parser.parse_args()
    result = check()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
