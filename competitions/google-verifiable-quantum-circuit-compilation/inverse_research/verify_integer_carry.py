"""Verify the pinned circuit's integer phase-repayment identity on its entire input domain."""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sys

import kickmix


SOURCE_SHA256 = "4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09"
DEFAULT_CHECKER = Path(__file__).resolve().parents[1] / "contextual_compilation" / "math_bridge"


def prove(circuit_path: Path, checker_dir: Path) -> dict:
    digest = hashlib.sha256(circuit_path.read_bytes()).hexdigest()
    if digest != SOURCE_SHA256:
        raise ValueError(f"The phase observation points are pinned to {SOURCE_SHA256}")

    sys.path.insert(0, str(checker_dir.resolve()))
    import check_record_polynomials as checker

    lines = str(kickmix.Circuit.from_file(circuit_path)).splitlines()
    measurement = lines.index("HMR q24 b2124")
    # A Z_POW exponent is a multiple of pi. The weights below use units of pi/4.
    observations = {measurement: (24, -4)}
    for index, line in enumerate(lines):
        tokens = line.split()
        if tokens[0] == "Z_POW" and tokens[-2:] == ["if", "b2124"]:
            weight = 4 * Fraction(tokens[2])
            if weight.denominator != 1:
                raise ValueError(f"Nonintegral quarter-unit at canonical row {index}")
            signed = (int(weight) + 4) % 8 - 4
            observations[index] = (int(tokens[1][1:]), signed)

    if len(observations) != 10:
        raise ValueError("Expected the measurement and its nine phase observations")
    anchors = [
        line_number
        for line_number, line in enumerate(checker.SOURCE_PATH.read_text().splitlines(), 1)
        if line.strip() == "counts[op] += 1"
    ]
    if len(anchors) != 1:
        raise ValueError("The exact interpreter's pre-instruction observation point changed")

    wire_values = {}

    def observe(code, line_number):
        if line_number != anchors[0]:
            return sys.monitoring.DISABLE
        frame = sys._getframe(1).f_locals
        index = frame["line_no"] - 1
        if index in observations:
            wire, _ = observations[index]
            wire_values[index] = dict(frame["quantum"][wire])

    # The callback observes the checked interpreter. Its quantum and classical state stay owned by the interpreter.
    monitor = sys.monitoring
    tool_id = 3
    monitor.use_tool_id(tool_id, "observing integer phase repayment")
    try:
        monitor.register_callback(tool_id, monitor.events.LINE, observe)
        monitor.set_local_events(tool_id, checker.analyze.__code__, monitor.events.LINE)
        report = checker.check_file(circuit_path, max_seconds=600)
    finally:
        monitor.set_local_events(tool_id, checker.analyze.__code__, 0)
        monitor.free_tool_id(tool_id)

    if wire_values.keys() != observations.keys():
        raise RuntimeError("The exact interpreter did not reach every phase observation")
    minimum = report["minimum_x"]
    maximum = report["maximum_x"]
    domain = (1 << (maximum + 1)) - (1 << minimum)
    sums = {0: domain}
    for index, (_, weight) in observations.items():
        polynomial = wire_values[index]
        if set(polynomial) - {0}:
            raise ValueError(f"The wire at row {index} depends on a measurement result")
        points = polynomial.get(0, 0)
        after = {}
        for value, support in sums.items():
            off = support & ~points
            on = support & points
            if off:
                after[value] = after.get(value, 0) | off
            if on:
                after[value + weight] = after.get(value + weight, 0) | on
        sums = after

    if sums != {0: domain}:
        raise ValueError("The signed integer identity fails on at least one input")
    return {
        "status": "PASS_FULL_DOMAIN_INTEGER_IDENTITY",
        "source_sha256": digest,
        "input_count": domain.bit_count(),
        "padded_measurement_variables": report["symbolic_fresh_hmr_variables"],
        "observed_wires_depend_on_measurement_records": False,
        "nonzero_integer_residual_count": 0,
        "measured_wire_one_inputs": wire_values[measurement].get(0, 0).bit_count(),
        "canonical_zero_based_rows": [
            {"index": index, "qubit": wire, "signed_quarter_units": weight}
            for index, (wire, weight) in sorted(observations.items())
        ],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("circuit", type=Path)
    parser.add_argument("--checker-dir", type=Path, default=DEFAULT_CHECKER)
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    receipt = json.dumps(prove(options.circuit, options.checker_dir), indent=2) + "\n"
    if options.output:
        options.output.write_text(receipt)
    else:
        print(receipt, end="")
