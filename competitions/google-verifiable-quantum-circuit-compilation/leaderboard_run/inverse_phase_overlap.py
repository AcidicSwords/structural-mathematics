"""Find the pinned 897Q inverse-phase kernels in a source and a portfolio KMX.

The opcode comparison ignores register names. The nonlinear comparison retains
the ordered products and the binary incidences from preceding products into their
controls. A matching incidence is a candidate for inspection, not an ABI proof.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np

HERE = Path(__file__).resolve().parent
PINS = {
    "source897": "2b862c0dabb4d619e2cc99cf9da4bbf19ffcb8283a64e17cafe8e1e73ba838c1",
    "portfolio900": "5175e9e3c4cf47de85306d65e72614f32b37edab768685bd0af57250bbff82f2",
}


def emit_templates(upstream, work):
    import kickmix
    sys.path.insert(0, str(HERE.parent / "latent_structure" / "dqi"))
    import phase33

    _, kernel, _ = phase33.load_upstream(upstream)
    templates = {}
    for kind in ("classical", "quantum"):
        for zero in (False, True):
            builder = kickmix.CircuitBuilder()
            data = builder.alloc_qubits(12)
            coeff = builder.alloc_bits(12) if kind == "classical" else builder.alloc_qubits(12)
            flag = builder.alloc_bits(1)[0] if zero else None
            kernel.phase_inverse12_quantum64(builder, data, coeff, zero_mask=flag)
            name = kind + ("-zero" if zero else "")
            templates[name] = work / (name + ".kmx")
            templates[name].write_bytes(str(builder.finish_circuit()).encode())
    return templates


def opcode_sequence(path, names):
    tape = bytearray()
    digest = hashlib.sha256()
    with path.open("rb") as fp:
        while lines := fp.readlines(4 << 20):
            digest.update(b"".join(lines))
            for line in lines:
                op = line.partition(b" ")[0].rstrip()
                tape.append(names.setdefault(op, len(names)))
    return tape, digest.hexdigest()


def occurrences(blob, pattern):
    count = 0
    start = blob.find(pattern)
    while start != -1:
        count += 1
        start = blob.find(pattern, start+1)
    return count


def charged_records(exe, path, width, work):
    out = work / (path.stem + ".bin")
    subprocess.run([str(exe), str(path), str(out), str(width)], check=True)
    return np.fromfile(out, dtype="<u8").reshape(-1, 8)


def incidence_hits(actual, template, mode):
    candidates = np.arange(len(actual) - len(template) + 1)
    if not len(candidates):
        return 0
    column = 2 + 3*mode
    rows = []
    for i, row in enumerate(template):
        width = min(i, 63)
        mask = np.uint64(((1 << width) - 1) << (64-width))
        kind = int(row[1])
        arity = 3 if kind == 2 else 2
        controls = sorted(int(value & mask) for value in row[column:column+arity])
        weight = sum(value.bit_count() for value in controls)
        rows.append((weight, i, kind, arity, mask, controls))
    for _, i, kind, arity, mask, controls in sorted(rows, reverse=True):
        observed = actual[candidates+i]
        inputs = np.sort(observed[:, column:column+arity] & mask, axis=1)
        candidates = candidates[(observed[:, 1] == kind) & np.all(inputs == controls, axis=1)]
        if not len(candidates):
            break
    return len(candidates)


def negative_controls(exe, reference_path, reference, names, work):
    lines = reference_path.read_text().splitlines()
    rerouted, mutated = [], []
    first = None
    for line in lines:
        rerouted.append(line)
        mutated.append(line)
        if line.startswith("CCX "):
            rerouted.extend(("CX q0 q1", "CX q0 q1"))
            if first is None:
                first = line.split()
                mutated.append(f"CX {first[-1]} {first[1]}")
    result = {}
    original, _ = opcode_sequence(reference_path, names)
    for label, rows in (("cancelling_CNOT_pairs", rerouted), ("added_target_to_control", mutated)):
        path = work / (label + ".kmx")
        path.write_text("\n".join(rows)+"\n", encoding="ascii")
        records = charged_records(exe, path, 64, work)
        tape, _ = opcode_sequence(path, names)
        result[label] = {
            "exact_opcode_matches": occurrences(tape, original),
            "nonlinear_incidence_matches": [incidence_hits(records, reference, mode) for mode in (0, 1)],
        }
    if result["cancelling_CNOT_pairs"]["nonlinear_incidence_matches"] != [1, 1]:
        raise ValueError("Transparent Clifford rerouting lost its nonlinear match")
    if result["added_target_to_control"]["nonlinear_incidence_matches"] != [0, 0]:
        raise ValueError("The dependency mutation escaped both comparisons")
    return result


def audit(source, portfolio, upstream, work):
    exe = work / "phase_incidence"
    subprocess.run(["g++", "-O3", "-std=c++20", str(HERE / "phase_incidence.cc"), "-o", str(exe)], check=True)
    templates = emit_templates(upstream, work)
    names, literal, charges, hashes = {}, {}, {}, {}
    for label, path in templates.items():
        literal[label], hashes[label] = opcode_sequence(path, names)
        charges[label] = charged_records(exe, path, 64, work)
    report = {
        "kernel_sha256": hashes,
        "internal_controls": negative_controls(exe, templates["classical"], charges["classical"], names, work),
        "modes": ["all_classical_guards_enabled", "unguarded_value_updates_only"],
        "circuits": {},
    }
    for label, path, width in (("source897", source, 897), ("portfolio900", portfolio, 900)):
        tape, digest = opcode_sequence(path, names)
        if digest != PINS[label]:
            raise ValueError(f"Unexpected canonical stream for {label}: {digest}")
        actual = charged_records(exe, path, width, work)
        counts = {name: occurrences(tape, ops) for name, ops in literal.items()}
        regions = {
            "classical34": charges["classical"],
            "quantum64": charges["quantum"],
            "outer_norm_and_six_inner": charges["classical"][:21],
            "scalar_inverse19": charges["classical"][15:34],
            "six_inner_and_three_inverse": charges["classical"][15:24],
        }
        report["circuits"][label] = {
            "kmx_sha256": digest, "physical_kmx_lines": len(tape), "static_toffoli_like": len(actual),
            "complete_opcode_matches": counts,
            "nonlinear_incidence_matches": {
                name: [incidence_hits(actual, region, mode) for mode in (0, 1)]
                for name, region in regions.items()
            },
        }
        del tape, actual
    expected = {"classical": 2, "classical-zero": 36, "quantum": 0, "quantum-zero": 0}
    if report["circuits"]["source897"]["complete_opcode_matches"] != expected:
        raise ValueError("The source census did not reproduce the 38 attributed calls")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("source_kmx", "portfolio_kmx", "upstream_root", "output"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        result = audit(args.source_kmx, args.portfolio_kmx, args.upstream_root, Path(directory))
    args.output.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
