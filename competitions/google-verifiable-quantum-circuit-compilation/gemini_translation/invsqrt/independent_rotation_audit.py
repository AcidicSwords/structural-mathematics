"""Independent scalar replay of the current inverse rotation obstructions.

This does not import certify_rotation_obstructions.py or check_exact_phase.py.
It executes the pinned circuit with scalar bits and Fraction phases, then
reconstructs every retained integer relation and both lattice exclusions.
It audits the fixed-source certificates; it is not an official verifier.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import importlib.metadata
import io
import json
import math
from pathlib import Path
import platform
import time

import kickmix as km


HERE = Path(__file__).resolve().parent
COMPETITION = HERE.parents[1]
SOURCE = COMPETITION / "structure_transport/reference_inputs/invsqrt.kmb"
SOURCE_SHA = "4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09"
RUNTIME_SHA = "d965e0ad42e7e3a147d4b28d6971a517f772dd79795cfc364be2fe9ffe3a7b80"


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def audit() -> dict:
    started = time.perf_counter()
    paths = {
        "circuit": SOURCE,
        "witnesses": HERE / "rotation_witnesses.json",
        "certificate": HERE / "rotation_obstructions.json",
        "certificate_checker": HERE / "certify_rotation_obstructions.py",
        "independent_checker": Path(__file__),
        "kickmix_module": Path(km.__file__),
    }
    snapshots = {key: path.read_bytes() for key, path in paths.items()}
    hashes = {key: digest(data) for key, data in snapshots.items()}
    if hashes["circuit"] != SOURCE_SHA or hashes["kickmix_module"] != RUNTIME_SHA:
        raise ValueError("Circuit or parser runtime differs from the reviewed source")
    if importlib.metadata.version("kickmix") != "1.0.0":
        raise ValueError("Unexpected Kickmix version")
    proof = json.loads(snapshots["certificate"])
    witness = json.loads(snapshots["witnesses"])
    if (proof["source_sha256"] != SOURCE_SHA or witness["source_sha256"] != SOURCE_SHA
            or proof["checker_sha256"] != hashes["certificate_checker"]
            or proof["witness_sha256"] != hashes["witnesses"]):
        raise ValueError("Certificate source bindings disagree")
    if [row["rotation"] for row in witness["rotations"]] != list(range(33)):
        raise ValueError("Witness rotations are not the complete ordered source set")
    if [row["removed_rotation"] for row in proof["certificates"]] != list(range(33)):
        raise ValueError("Certificate rotations are not the complete ordered source set")
    circuit = km.Circuit.from_file(io.BytesIO(snapshots["circuit"]))
    canonical = str(circuit)
    ops, angles = [], []
    for line in canonical.splitlines():
        tokens = line.split()
        if not tokens or tokens[0] in ("REGISTER", "APPEND_TO_REGISTER", "INFO_TAG"):
            continue
        op, args = tokens[0], tokens[1:]
        local = None
        if "if" in args:
            index = args.index("if")
            local = int(args[index + 1][1:])
            args = args[:index]
        variable, angle = None, None
        if op == "Z_POW":
            angle = Fraction(args[1]) / 2
            if Fraction(args[1]).denominator > 4:
                variable = len(angles)
                angles.append(angle)
            args = args[:1]
        ops.append((op, [int(token[1:]) for token in args], local, angle, variable))
    if len(angles) != 33:
        raise ValueError("Pinned source does not have the expected 33 rotation sites")
    input_wires = [int(str(q)[1:]) for q in circuit.register_data["x"]]
    xs = sorted({term["x"] for row in witness["rotations"] for term in row["coefficients"]})
    if any(type(x) is not int or not 1 <= x <= 3_133_452 for x in xs):
        raise ValueError("Witness input is outside the actual domain")
    seen = {}
    for x in xs:
        quantum, classical = [0] * circuit.num_qubits, [0] * circuit.num_bits
        active, stack, features, phase = 1, [], [0] * 33, Fraction()
        for i, q in enumerate(input_wires):
            quantum[q] = (x >> i) & 1
        initial = quantum.copy()
        for op, args, local, angle, variable in ops:
            condition = active & (1 if local is None else classical[local])
            if op == "PUSH_CONDITION":
                stack.append(active)
                active = condition
                continue
            if op == "POP_CONDITION":
                active = stack.pop()
                continue
            if variable is not None:
                features[variable] = condition * quantum[args[0]]
            if not condition:
                continue
            if op == "X":
                quantum[args[0]] ^= 1
            elif op == "CX":
                quantum[args[1]] ^= quantum[args[0]]
            elif op == "CCX":
                quantum[args[2]] ^= quantum[args[0]] & quantum[args[1]]
            elif op == "SWAP":
                quantum[args[0]], quantum[args[1]] = quantum[args[1]], quantum[args[0]]
            elif op == "CSWAP":
                if quantum[args[0]]:
                    quantum[args[1]], quantum[args[2]] = quantum[args[2]], quantum[args[1]]
            elif op == "HMR":
                quantum[args[0]], classical[args[1]] = 0, 0
            elif op == "R":
                if quantum[args[0]]:
                    raise ValueError("Dirty reset on a witness input")
            elif op == "BIT_STORE0":
                classical[args[0]] = 0
            elif op == "BIT_STORE1":
                classical[args[0]] = 1
            elif op == "BIT_INVERT":
                classical[args[0]] ^= 1
            elif op == "Z_POW":
                phase += angle * quantum[args[0]]
            elif op in ("Z", "CZ", "CCZ", "NEG"):
                mask = 1
                for q in args:
                    mask *= quantum[q]
                phase += Fraction(mask, 2)
            else:
                raise ValueError(f"Unsupported source operation: {op}")
        if stack or quantum != initial:
            raise ValueError("Witness input not restored or scratch not clean")
        seen[x] = (features, phase % 1)

    denominator = 1 << 216
    checks = []
    for row, claimed in zip(witness["rotations"], proof["certificates"], strict=True):
        j, terms = row["rotation"], row["coefficients"]
        if not terms or len({term["x"] for term in terms}) != len(terms):
            raise ValueError("Empty or duplicate-input relation")
        if any(type(term["coefficient"]) is not int or not term["coefficient"] for term in terms):
            raise ValueError("Noninteger or zero coefficient")
        if sum(term["coefficient"] for term in terms) != 0:
            raise ValueError("Global-phase column is not annihilated")
        residual = [sum(term["coefficient"] * seen[term["x"]][0][k] for term in terms)
                    for k in range(33)]
        if any(value for k, value in enumerate(residual) if k != j):
            raise ValueError("Retained feature relation is false")
        fixed = sum((term["coefficient"] * (seen[term["x"]][1]
                     - angles[j] * seen[term["x"]][0][j]) for term in terms), Fraction())
        if fixed != Fraction(claimed["weighted_fixed_phase"]):
            raise ValueError("Independent weighted fixed phase differs")
        low = high = 0
        for term in terms:
            x, coefficient = term["x"], term["coefficient"]
            root = math.isqrt((1 << 384) // x)
            if not root * root * x <= (1 << 384) < (root + 1) ** 2 * x:
                raise ValueError("Invalid exact inverse-square-root enclosure")
            left, right = root * ((1 << 24) - 1), (root + 1) * ((1 << 24) + 1)
            low += coefficient * (left if coefficient > 0 else right)
            high += coefficient * (right if coefficient > 0 else left)
        interval = claimed["target_outer_interval"]
        if (low != interval["lower_numerator"] or high != interval["upper_numerator"]
                or interval["denominator_power_of_two"] != 216):
            raise ValueError("Independent interval differs")
        lattice_checks = []
        for period, lowkey, highkey in (
                (Fraction(1), "minimum_possible_integer", "maximum_possible_integer"),
                (Fraction(1, 8), "minimum_possible_eighth_integer", "maximum_possible_eighth_integer")):
            first = math.ceil((Fraction(low, denominator) - fixed) / period)
            last = math.floor((Fraction(high, denominator) - fixed) / period)
            if first != claimed[lowkey] or last != claimed[highkey] or first <= last:
                raise ValueError("Independent exact lattice exclusion failed")
            lattice_checks.append({"period_turns": str(period), "first_possible_integer": first,
                                   "last_possible_integer": last, "excluded": True})
        checks.append({"rotation": j, "witness_inputs": len(terms),
                       "constant_and_remaining_features_annihilated": True,
                       "removed_feature_residual": residual[j], "weighted_fixed_phase": str(fixed),
                       "target_interval_matches": True, "lattices": lattice_checks})
    if any(path.read_bytes() != snapshots[key] for key, path in paths.items()):
        raise ValueError("Bound source, proof, runtime, or checker changed during audit")
    return {
        "status": "PASS_INDEPENDENT_SCALAR_REPLAY_AND_INTERVAL_CHECK",
        "bindings_sha256": hashes, "canonical_circuit_sha256": digest(canonical.encode()),
        "python_version": platform.python_version(), "kickmix_version": importlib.metadata.version("kickmix"),
        "source_qubits": circuit.num_qubits, "rotation_features": len(angles),
        "witness_inputs": len(xs), "witness_input_values": xs, "certificates": len(checks),
        "input_restoration_and_clean_scratch": True,
        "phase_checker_implementation": "separate scalar gate interpreter and Fraction phases; neither certificate checker nor frozen evaluator imported",
        "raw_measurement_record": "zero at every executed HMR",
        "exact_acceptance_arithmetic": "integer Boolean observations, integer relations, Fraction phases, integer square-root enclosures, Fraction lattice ceil/floor",
        "checks": checks, "seconds": time.perf_counter() - started,
        "official_verifier": False,
        "scope": "Independently validates all 33 fixed-source phase-language obstructions on their finite witnesses. Zero record is necessary, not an all-record acceptance certificate. No different nonlinear computation, new observations, general rotation/Toffoli lower bound, or score claim.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE / "independent_rotation_audit.json")
    args = parser.parse_args()
    result = audit()
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in ("status", "witness_inputs", "certificates", "seconds")}, indent=2))
