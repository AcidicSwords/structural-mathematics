"""Screen one actual public DQI phase kernel on its exact finite-field domain.

By default this replays the included small public component snapshot. Optional
--upstream-root regenerates it from the reviewed Apache-2.0 public component
source. No notebook wrapper is run. No whole-decoder improvement is claimed.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys

import kickmix as km
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(__file__).resolve().parent


def binary_span(columns, target):
    pivots = {}
    for column in columns:
        while column:
            top = column.bit_length() - 1
            if top in pivots:
                column ^= pivots[top]
            else:
                pivots[top] = column
                break
    while target:
        top = target.bit_length() - 1
        if top not in pivots:
            return False, len(pivots)
        target ^= pivots[top]
    return True, len(pivots)


def extend_span(pivots, columns):
    for column in columns:
        while column:
            top = column.bit_length() - 1
            if top in pivots:
                column ^= pivots[top]
            else:
                pivots[top] = column
                break


def in_span(pivots, target):
    while target:
        top = target.bit_length() - 1
        if top not in pivots:
            return False
        target ^= pivots[top]
    return True


def poly_mul(a, b, modulus=0x1053):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 0x1000:
            a ^= modulus
    return result


def poly_power(a, exponent):
    result = 1
    while exponent:
        if exponent & 1:
            result = poly_mul(result, a)
        a = poly_mul(a, a)
        exponent >>= 1
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circuit", type=Path, default=OUT / "dqi_inverse_phase34.kmx")
    parser.add_argument("--upstream-root", type=Path, help="Optional external src/dqi/pro_q2_897 directory for regeneration")
    parser.add_argument("--checker", type=Path, default=ROOT.parent / "contextual_compilation/math_bridge/check_record_polynomials.py")
    parser.add_argument("--output", type=Path, default=OUT / "dqi_inverse_phase_screen.json")
    options = parser.parse_args()
    upstream = options.upstream_root.resolve() if options.upstream_root is not None else None
    circuit_raw = None
    if upstream is not None:
        sys.path.insert(0, str(upstream))
        sys.modules["circ"] = km
        from exp.fold_cached_norm.phase34 import phase_inverse34
        builder = km.CircuitBuilder()
        inputs = builder.alloc_qubits(12)
        mask = builder.alloc_bits(12)
        builder.bit_store(mask, False)
        builder.x(mask[0])
        phase_inverse34(builder, inputs, mask)
        circuit = builder.finish_circuit()
    else:
        circuit_raw = options.circuit.read_bytes()
        circuit = km.Circuit.from_file(io.BytesIO(circuit_raw), options.circuit.suffix[1:])
    text = str(circuit)
    stats = circuit.operation_statistics()

    inverses = [poly_power(x, 4094) if x else 0 for x in range(4096)]
    expected = np.array([value & 1 for value in inverses], dtype=np.uint8)
    # f_m(x)=m.inv0(x). If m_j=LSB(s^-1*e_j), then
    # f_m(x)=LSB(inv0(s*x)). Check the full map on a field basis.
    # Distinct nonzero masks prove every character has such a normalization.
    mask_to_scale = {}
    for scale in range(1, 4096):
        row = sum((poly_mul(inverses[scale], 1 << bit) & 1) << bit for bit in range(12))
        assert row and row not in mask_to_scale
        mask_to_scale[row] = scale
    assert len(mask_to_scale) == 4095
    sim = km.Simulator(batch_size=4096, seed=20261202)
    xs = np.arange(4096, dtype=np.uint64)
    for q in range(circuit.num_qubits):
        sim.write_across_shots(km.q(q), ((xs >> q) & 1).astype(bool) if q < 12 else np.zeros(4096, dtype=bool))
    sim.do(circuit)
    for shot in range(4096):
        assert (sim.read_shot_phase(shot_index=shot) % 2) == int(expected[shot]), shot
        for q in range(circuit.num_qubits):
            assert bool(sim.read_within_shot(km.q(q), shot_index=shot)) == (bool(shot >> q & 1) if q < 12 else False)

    checker_raw = options.checker.read_bytes()
    sys.path.insert(0, str(options.checker.parent))
    spec = importlib.util.spec_from_file_location("public_dqi_component_checker", options.checker)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    all_records = checker.analyze(text, qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
                                 input_qubits=list(range(12)), minimum=0, maximum=4095)

    # Capture the actual forward data predicates under the all-zero raw record.
    # This screen asks when the inverse character first belongs to the span of
    # free Z/CZ observations on live wires. It does NOT infer a safe or cheap
    # cleanup from a span membership result.
    domain = (1 << 4096) - 1
    q = [sum(((x >> bit) & 1) << x for x in range(4096)) if bit < 12 else 0
         for bit in range(circuit.num_qubits)]
    c = [0] * circuit.num_bits
    target = sum(int(value) << x for x, value in enumerate(expected))
    phase = 0
    active = 1
    stack = []
    t_count = 0
    checks = []
    previous_t = -1
    time_expanded_basis = {}
    for index, line in enumerate(text.splitlines()):
        tokens = line.split()
        if not tokens:
            continue
        op, args = tokens[0], tokens[1:]
        if op in {"APPEND_TO_REGISTER", "REGISTER", "INFO_TAG"}:
            continue
        local = 1
        if "if" in args:
            position = args.index("if")
            local = c[int(args[position + 1][1:])]
            args = args[:position]
        if op == "PUSH_CONDITION":
            stack.append(active)
            active &= local
            continue
        if op == "POP_CONDITION":
            active = stack.pop()
            continue
        if not (active and local):
            continue
        if op.startswith("BIT_"):
            bit = int(args[0][1:])
            c[bit] = {"BIT_STORE0": 0, "BIT_STORE1": 1, "BIT_INVERT": 1 ^ c[bit]}[op]
            continue
        if op == "HMR":
            q[int(args[0][1:])] = 0
            c[int(args[1][1:])] = 0
        elif op in {"Z", "CZ", "CCZ", "NEG"}:
            value = domain
            for arg in args:
                value &= q[int(arg[1:])]
            phase ^= value
            if op == "CCZ":
                t_count += 1
        else:
            wires = [int(arg[1:]) for arg in args]
            if op == "X":
                q[wires[0]] ^= domain
            elif op == "CX":
                q[wires[1]] ^= q[wires[0]]
            elif op == "CCX":
                q[wires[2]] ^= q[wires[0]] & q[wires[1]]
                t_count += 1
            elif op == "SWAP":
                a, b = wires
                q[a], q[b] = q[b], q[a]
            elif op == "R":
                assert q[wires[0]] == 0
            else:
                raise AssertionError((index, line))
        if t_count != previous_t:
            live = list(set(q) - {0, domain})
            columns = [domain] + live + [a & b for i, a in enumerate(live) for b in live[i + 1:]]
            fits, rank = binary_span(columns, target ^ phase)
            extend_span(time_expanded_basis, columns)
            checks.append({"line_index": index, "executed_toffoli_so_far": t_count,
                           "available_observation_rank": rank, "residual_in_quadratic_span": fits,
                           "time_expanded_observation_rank": len(time_expanded_basis),
                           "target_in_time_expanded_span": in_span(time_expanded_basis, target),
                           "nonconstant_live_predicates": len(live)})
            previous_t = t_count
    assert phase == target
    assert all(q[bit] == sum(((x >> bit) & 1) << x for x in range(4096)) for bit in range(12))
    assert not any(q[12:])
    files = {}
    for module in list(sys.modules.values()):
        path = getattr(module, "__file__", None)
        if upstream is not None and path and Path(path).resolve().is_relative_to(upstream):
            p = Path(path).resolve()
            files[str(p.relative_to(upstream))] = hashlib.sha256(p.read_bytes()).hexdigest()
    reference_path = OUT / "dqi_inverse_phase_reference.json"
    reference = json.loads(reference_path.read_text())
    reference_matches = hashlib.sha256(text.encode()).hexdigest() == reference["canonical_circuit_sha256"]
    if upstream is None and reference_matches:
        files = reference["source_files_sha256"]
    assert options.checker.read_bytes() == checker_raw
    if circuit_raw is not None:
        assert options.circuit.read_bytes() == circuit_raw
    report = {"status": "PASS_EXACT_PUBLIC_DQI_COMPONENT_SCREEN",
              "source_repository_commit": "884620713e9a074503f90b4435500b4d941f7817",
              "reference_component": "src/dqi/pro_q2_897/exp/fold_cached_norm/phase34.py::phase_inverse34",
              "matches_reference_component": reference_matches,
              "generation_mode": "external upstream regeneration" if upstream is not None else "retained canonical component replay",
              "attribution": "The retained reference is SomeJoint's public Apache-2.0 component, not our circuit design",
              "source_files_sha256": files,
              "audit_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "reference_receipt_sha256": hashlib.sha256(reference_path.read_bytes()).hexdigest(),
              "record_checker_sha256": hashlib.sha256(checker_raw).hexdigest(),
              "canonical_circuit_sha256": hashlib.sha256(text.encode()).hexdigest(),
              "field_modulus": 0x1053, "input_count": 4096,
              "character": "least significant polynomial-basis bit of inv0(x)",
              "character_normalization": {"nonzero_masks_covered": len(mask_to_scale),
                  "field_basis_pair_checks": 4095 * 12,
                  "law": "mask.inv0(x) = LSB(inv0(scale*x)); scale is determined classically by mask",
                  "quantum_linear_maps": "multiply by scale before the fixed character, by scale^-1 afterwards; Clifford-only for classical scale",
                  "scope": "normalization is an exact representation law, not a gate saving by itself; the public GF64 component already uses this law"},
              "num_qubits": circuit.num_qubits, "static_toffoli_like": stats.num_toffoli_like,
              "sampled_phases_match_independent_polynomial_arithmetic": True,
              "all_measurement_records_certificate": all_records,
              "restricted_forward_span_checks": checks,
              "scope": "Real public DQI component, all field inputs, exact all-record independence plus independent polynomial-field phase check. Forward-span screen alone does not establish a compilable replacement or decoder-level savings."}
    for protected in (options.circuit, options.checker, reference_path, Path(__file__)):
        if options.output.resolve() == protected.resolve() or (options.output.exists() and protected.exists() and options.output.samefile(protected)):
            raise ValueError("Output aliases a protected input")
    options.output.parent.mkdir(parents=True, exist_ok=True)
    options.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "qubits": circuit.num_qubits,
                      "static_toffoli_like": stats.num_toffoli_like,
                      "first_forward_span_fit": next((row for row in checks if row["residual_in_quadratic_span"]), None),
                      "all_record_status": all_records["status"]}, indent=2))


if __name__ == "__main__":
    main()
