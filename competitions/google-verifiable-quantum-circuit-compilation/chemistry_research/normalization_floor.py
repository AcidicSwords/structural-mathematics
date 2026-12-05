"""Compute the factorization-independent FeMoCo normalization floor from fixed organizer inputs."""

import argparse
from ast import Assign, Constant, Name, UnaryOp, USub, parse
from fractions import Fraction
import hashlib
from itertools import product
import json
from math import sqrt
from pathlib import Path

import numpy as np


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def constant(path, identifier):
    for statement in parse(path.read_text(encoding="utf-8")).body:
        if isinstance(statement, Assign) and any(
            isinstance(key, Name) and key.id == identifier for key in statement.targets
        ):
            value = statement.value
            if isinstance(value, UnaryOp) and isinstance(value.op, USub):
                return -value.operand.value
            if isinstance(value, Constant):
                return value.value
    raise ValueError(f"Missing literal {identifier} in {path}")


def test_identity():
    # One column of two signed weights, one offset, two signed eigenvalues.
    # This tests the exact identity directly, including positive and negative offsets.
    c = Fraction(-7, 3)
    cases = 0
    for left, right, offset, x, y in product(range(-2, 3), repeat=5):
        mass = abs(left) + abs(right) + abs(offset + left + right)
        norm = abs(x) + abs(y) + Fraction(mass**2, 4)
        gap = c + abs(x) + abs(y) - x - y + Fraction(offset**2, 2)
        slack = 2 * (max(x, 0) + max(y, 0)) + Fraction(mass**2 - offset**2, 2)
        if 2 * norm - gap != -c + slack or slack < 0:
            raise ValueError("The signed spectrum or column convention is inconsistent")
        cases += 1
    return cases


def bound(data, replay):
    host = data / "verifiers/dfthcsos"
    ref = host / "scoreinfra/reference.py"
    verifier = host / "verify.py"
    fcidump = host / "FeMoCo76o113e.fcidump"
    shifts = host / "FeMoCo76o113e.fixed_shifts.npz"
    measured = json.loads(replay.read_text(encoding="utf-8"))
    pins = measured["ordinary_candidate"]["host_verifier_sha256"]
    for file in (ref, verifier, host / "scoreinfra/dfthc_math.py"):
        if digest(file) != pins[file.relative_to(data).as_posix()]:
            raise ValueError(f"Organizer code differs from measured release: {file}")
    if digest(fcidump) != constant(ref, "FCIDUMP_SHA256") or digest(shifts) != constant(
        ref, "FIXED_SHIFTS_SHA256"
    ):
        raise ValueError("Fixed physical inputs differ from the organizer release")
    with fcidump.open("rb") as stream:
        stream.seek(-512, 2)
        core_row = stream.read().splitlines()[-1].split()
    if core_row[1:] != [b"0"] * 4:
        raise ValueError("FCIDUMP energy row missing")
    with np.load(shifts, allow_pickle=False) as z:
        n = int(constant(ref, "ORBITALS"))
        j = np.arange(1, n + 1)
        diag = np.asarray(z["Hsym_lower"], dtype=np.float32)[j * (j + 1) // 2 - 1]
        beta = float(z["H1_I"]) - 0.5 * float(diag.sum(dtype=np.float64))
        if beta != float(z["beta_1"]):
            raise ValueError("Native fixed-shift conversion disagrees")
    c = (
        Fraction(float(constant(ref, "UPPER_ENERGY")))
        - Fraction(float(core_row[0]))
        + constant(ref, "ELECTRONS") * Fraction(beta)
    )
    gap = Fraction(float(constant(verifier, "E_GAP_FLOOR")))
    if c >= 0 or gap <= 0:
        raise ValueError("The system constants do not imply a positive floor")
    square = -c * gap
    floor = sqrt(float(square))
    ceiling = measured["single_component_cost_caps"]["dfthcsos"]
    return {
        "exact_small_signed_cases": test_identity(),
        "fixed_fcidump_sha256": digest(fcidump),
        "fixed_shifts_sha256": digest(shifts),
        "physical_constant": str(c),
        "strict_gap_floor_native": str(gap),
        "normalization_floor_squared_exact": str(square),
        "normalization_floor": floor,
        "leader_score_in_replay": measured["public_leader"],
        "chemistry_cap_holding_other_components_fixed": ceiling,
        "required_qubit_times_toffoli_below": ceiling / floor,
        "required_gates_at_405_qubits_below": ceiling / (405 * floor),
        "required_angle_single_pass_at_405_qubits_and_6422_fixed_below": (
            ceiling / (405 * floor) - 6422
        )
        / 2,
        "competitive_score_floor_at_405_qubits_12872_gates": floor * 405 * 12872,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("organizer_data", type=Path)
    parser.add_argument("portfolio_replay", type=Path)
    args = parser.parse_args()
    print(
        json.dumps(
            bound(args.organizer_data, args.portfolio_replay), indent=2, allow_nan=False
        )
    )
