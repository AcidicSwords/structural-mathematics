"""Independent exact replay of the three scalar inverse phase specifications.

Uses Python arbitrary-precision integers and math.isqrt; does not import the
NumPy producer, its coefficient function, or its arithmetic implementation.
The accepted contract is phase accuracy only, not a coherent-channel contract.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import platform
import struct
import time

N = 3_133_452
E = 1 << 24
TURN = 1 << 64
SPECS = {
    "root9_phase35": (9, 27, 30, 35, (1073741819, -1073718940, 1594979306)),
    "root8_phase36": (8, 30, 32, 36, (4294967138, -4294603703, 6318153055)),
    "root8_phase35_weighted": (8, 31, 35, 35, (34359737221, -34356994308, 50568257590)),
}


def scalar(x: int, k: int, P: int, Q: int, L: int, coefficients: tuple[int, int, int]) -> int:
    s = (22-x.bit_length())//2
    n = x * (1 << (2*s))
    shift = 22-2*k
    r = math.isqrt(n//(1 << shift))
    remainder = n - (1 << shift)*r*r
    # Two ordinary divisions by the SAME root; no r^2 divisor is constructed.
    d = (remainder*(1 << (P-shift-1)))//r
    u = (d+r//2)//r
    A, B, C = coefficients
    v = B + (C*u + (1 << (P-1)))//(1 << P)
    value = A + (u*v + (1 << (P-1)))//(1 << P)
    power = L+s-(11-k)-Q
    if power >= 0:
        num, den = value*(1 << power), r
    else:
        num, den = value, r*(1 << -power)
    return (num+den//2)//den


def accepted(x: int, phase: int, L: int) -> bool:
    D = 1 << L
    square = phase*phase*x*E*E
    return (D*(E-1))**2 <= square <= (D*(E+1))**2


def replay(name: str, spec: tuple, expected_digest: str) -> dict:
    k, P, Q, L, coefficients = spec
    denominator = 1 << L
    lower = (denominator*(E-1))**2
    upper = (denominator*(E+1))**2
    digest = hashlib.sha256()
    block = bytearray()
    minimum_slack = None
    minimum_slack_x = None
    min_host_margin = None
    min_host_x = None
    max_ratio_num, max_ratio_den, max_ratio_x = 0, 1, 1
    for x in range(1, N+1):
        p = scalar(x, *spec)
        square = p*p*x*E*E
        if p <= 0 or square < lower or square > upper:
            raise AssertionError((name, "real phase failure", x, p, square-lower, upper-square))
        slack = min(square-lower, upper-square)
        if minimum_slack is None or slack < minimum_slack:
            minimum_slack, minimum_slack_x = slack, x
        # Same exact nearest-target/floored-tolerance convention as the retained
        # host-rounding proof. This additionally checks its integer phase rule.
        root = math.isqrt((1 << 130)//x)
        target = ((root+1)//2) % TURN
        tolerance = root//(1 << 25)
        tracked = (p << (64-L)) % TURN
        distance = abs(((tracked-target+TURN//2) % TURN)-TURN//2)
        margin = tolerance-distance
        if margin < 0:
            raise AssertionError((name, "rounded host phase failure", x, p, margin))
        if min_host_margin is None or margin < min_host_margin:
            min_host_margin, min_host_x = margin, x
        if distance*max_ratio_den > max_ratio_num*tolerance:
            max_ratio_num, max_ratio_den, max_ratio_x = distance, tolerance, x
        block.extend(struct.pack("<q", p))
        if len(block) >= 65536:
            digest.update(block)
            block.clear()
    digest.update(block)
    if digest.hexdigest() != expected_digest:
        raise AssertionError((name, "complete phase digest mismatch", digest.hexdigest(), expected_digest))
    # A phase-only certificate must reject an altered readout even when the
    # integer arithmetic producing all other inputs remains unchanged.
    p = scalar(max_ratio_x, *spec)
    corruptions = {"plus_eight_lattice_units": accepted(max_ratio_x, p+8, L),
                   "minus_eight_lattice_units": accepted(max_ratio_x, p-8, L)}
    if any(corruptions.values()):
        raise AssertionError((name, "expected both eight-unit corruptions to fail", corruptions))
    rotations = L-3
    synthesis_epsilon = math.pi*(min_host_margin/TURN)/rotations
    rotation_charge_diagnostic = rotations*(0.56*math.log2(1/synthesis_epsilon)+5.3)/4
    return {
        "name": name, "inputs_checked": N, "real_phase_failures": 0,
        "rounded_host_phase_failures": 0, "phase_sha256": digest.hexdigest(),
        "minimum_squared_acceptance_slack": str(minimum_slack), "slack_witness_x": minimum_slack_x,
        "minimum_integer_host_margin": min_host_margin, "host_margin_x": min_host_x,
        "minimum_margin_turns_exact": f"{min_host_margin}/{TURN}",
        "worst_integer_phase_ratio_exact": f"{max_ratio_num}/{max_ratio_den}",
        "worst_integer_phase_ratio_diagnostic": max_ratio_num/max_ratio_den,
        "worst_integer_phase_x": max_ratio_x,
        "corrupted_readouts_rejected": {key: not value for key, value in corruptions.items()},
        "phase_basis_fine_bits": rotations,
        "conditional_synthesis_charge_diagnostic": rotation_charge_diagnostic,
        "charge_scope": "Only the stated synthesis formula on an already available binary phase word; arithmetic, coherent implementation and cleanup are unpriced.",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, default=Path(__file__).with_name("integer_phase_receipt.json"))
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("integer_phase_audit.json"))
    args = parser.parse_args()
    started = time.perf_counter()
    receipt = json.loads(args.receipt.read_text())
    producer = Path(__file__).with_name("fixed_point.py")
    if receipt["source_sha256"] != hashlib.sha256(producer.read_bytes()).hexdigest():
        raise ValueError("Producer source binding failed")
    rows = receipt["cases"]
    if len(rows) != len(SPECS) or {r["name"] for r in rows} != set(SPECS):
        raise ValueError("Unexpected case coverage")
    results = []
    for row in rows:
        actual = (row["root_bits"], row["u_bits"], row["coefficient_bits"], row["phase_bits"], tuple(row["coefficients"]))
        if actual != SPECS[row["name"]]:
            raise ValueError("Declared parameters differ from independent checker contract")
        result = replay(row["name"], actual, row["phase_sha256"])
        results.append(result)
        print(json.dumps(result), flush=True)
    output = {"status": "PASS_EXACT_ALL_INPUT_SCALAR_PHASE", "domain": [1, N],
              "scope": "Exact scalar phase accuracy only. Input restoration, scratch cleanup, all measurement outcomes and complete circuit cost are not supplied by this checker.",
              "producer_sha256": hashlib.sha256(producer.read_bytes()).hexdigest(),
              "receipt_sha256": hashlib.sha256(args.receipt.read_bytes()).hexdigest(),
              "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "python": platform.python_version(), "results": results,
              "elapsed_seconds": time.perf_counter()-started}
    args.output.write_text(json.dumps(output, indent=2)+"\n")


if __name__ == "__main__":
    main()
