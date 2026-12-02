"""Bind a complete wire-role census to the canonical 900-qubit public DQI source.

This refuses to rewrite registered input wires and records the first obstruction
to treating each actual scratch wire as exclusively a simple product temporary.
The necessary syntactic screen does not assert a general quantum width bound.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
PIN = "5175e9e3c4cf47de85306d65e72614f32b37edab768685bd0af57250bbff82f2"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def register_map(path):
    registers, names, position = {}, {}, {}
    with path.open() as source:
        for line_number, line in enumerate(source, 1):
            tokens = line.split()
            if tokens[0] == "APPEND_TO_REGISTER":
                wire, reg = tokens[1:3]
                if wire.startswith("q"):
                    index = position.get(reg, 0)
                    registers[int(wire[1:])] = {"register_id": reg, "index_in_register": index,
                                                "declaration_line": line_number}
                    position[reg] = index + 1
            elif tokens[0] == "REGISTER":
                names[tokens[1]] = json.loads(" ".join(tokens[2:]))
            elif tokens[0] != "INFO_TAG":
                break
    for entry in registers.values():
        entry["register_name"] = names[entry["register_id"]]
    return registers


def audit(source):
    if digest(source) != PIN:
        raise ValueError("Canonical public DQI KMX digest mismatch")
    registrations = register_map(source)
    with TemporaryDirectory(prefix="dqi-wire-ledger-") as directory:
        executable = Path(directory) / "wire_ledger"
        subprocess.run(["g++", "-O3", "-std=c++17", str(HERE / "wire_ledger.cc"), "-o", str(executable)], check=True)
        result = subprocess.run([str(executable), str(source)], check=True, stdout=subprocess.PIPE)
    census = json.loads(result.stdout)
    if digest(source) != PIN:
        raise ValueError("Canonical KMX changed during the census")
    wires = census["wires"]
    if {wire["q"] for wire in wires if wire["registered_input"]} != set(registrations):
        raise ValueError("Independent metadata parsers disagree")
    scratch = [wire for wire in wires if not wire["registered_input"]]
    if len(wires) != 900 or len(registrations) != 840 or len(scratch) != 60:
        raise ValueError("Unexpected circuit/register widths")
    for wire in wires:
        if wire["q"] in registrations:
            wire["registration"] = registrations[wire["q"]]
    candidates = [wire["q"] for wire in scratch
                  if wire["mentions"] and not wire["first_outside_simple_product_roles"]]
    return {
        "status": "PASS_COMPLETE_NATIVE_WIRE_ROLE_CENSUS",
        "kmx_sha256": PIN, "kmx_bytes": source.stat().st_size,
        "python_checker_sha256": digest(Path(__file__)),
        "streaming_census_source_sha256": digest(HERE / "wire_ledger.cc"),
        "physical_kmx_lines": census["physical_kmx_lines"],
        "registered_quantum_inputs": len(registrations), "actual_scratch_count": len(scratch),
        "highest_60_ids_are_all_registered_inputs": all(wires[q]["registered_input"] for q in range(840, 900)),
        "actual_scratch_ids": [wire["q"] for wire in scratch],
        "scratch_wires_using_only_simple_product_roles": candidates,
        "highest_60_wire_ledger": wires[840:900],
        "actual_scratch_wire_ledger": scratch,
        "rewrite_performed": False,
        "scope": "Complete source-bound operand-role census. Registered input wires cannot be dropped. The product-temporary screen permits only CCX target, CX control, and HMR value roles and is a necessary syntactic condition for deleting an entire wire using only that literal macro. Failed screens do not preclude a different basis, multiple lifetime-specific rewrites, or a different circuit.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path, default=HERE / "wire_lifetime_audit.json")
    args = parser.parse_args()
    result = audit(args.source)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: value for key, value in result.items()
                      if key not in {"highest_60_wire_ledger", "actual_scratch_wire_ledger"}}, indent=2))


if __name__ == "__main__":
    main()
