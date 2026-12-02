"""Reproduce exact Cartier identities, native-bound cases, and the phase primitive."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import random
import sys
import time

import numpy as np

from cartier import (COMPETITION, DEGREE, F, add, mul, scale, square, mod,
                     divmod_poly, derivative, gcd, evaluate, root_product,
                     cartier, iterate, laurent_moments, moment_by_bits,
                     residue_pair, coefficient_phase, phase_circuit,
                     adjoint_linear_forms, interpolation_cards, native_affine_wrapper,
                     certify_phase_block, AFFINE_ONE)

EXPECTED_CUT_SHA = "7b5985078112399e5253a942456b5e7b2ec941b85eda0e5e954f088a5c4105c7"
EXPECTED_PARENT_SHA = "3fb3bafb43fe78f55c2d3f8b8ca996dd20738f177992cef3fca227b481ffcc0f"
EXPECTED_KMX_SHA = "5175e9e3c4cf47de85306d65e72614f32b37edab768685bd0af57250bbff82f2"


def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def api_boundary_checks():
    """Bounded malformed-input tests for the branch and affine-sentinel boundary."""
    weights = [0]*35
    for branch in (0, 1):
        rows = adjoint_linear_forms(weights, branch)
        if len(rows) != 35 or any(len(row) != 36 or any(row) for row in rows):
            raise AssertionError("A valid branch no longer has the expected zero receiver")
    rejected_branches = []
    for branch in (-1, 2, 3, 12):
        try:
            adjoint_linear_forms(weights, branch)
        except ValueError:
            rejected_branches.append(branch)
        else:
            raise AssertionError("An invalid outer Cartier branch was accepted")
    for branch in (-1, 2):
        try:
            phase_circuit(weights, branch)
        except ValueError:
            pass
        else:
            raise AssertionError("The phase emitter did not propagate the outer-branch guard")
    certify_phase_block(["Z q0"], [1])
    certify_phase_block(["Z q839"], [1 << 839])
    certify_phase_block(["X q839", "Z q839", "X q839"], [(1 << 839) ^ AFFINE_ONE])
    bad = [(["Z q840"], [AFFINE_ONE]),
           (["CX q839 q840"], [1]),
           (["X q841"], [1]),
           (["Z q-1"], [1]),
           (["SWAP q840 q0"], [1]),
           (["CCZ q0 q1 q900"], [1, 2, 4])]
    rejected_wires = []
    for lines, forms in bad:
        try:
            certify_phase_block(lines, forms)
        except ValueError:
            rejected_wires.append(lines[0])
        else:
            raise AssertionError("A physical wire outside the certificate carrier was accepted")
    return dict(valid_outer_branches_checked=[0, 1], invalid_outer_branches_rejected=rejected_branches,
                phase_emitter_invalid_branch_checks=2,
                valid_boundary_and_affine_constant_blocks=3,
                invalid_physical_wire_blocks_rejected=rejected_wires,
                physical_wire_domain=[0, 839], affine_constant_tag_bit=840)


def polynomial_checks():
    rng = random.Random(20261202)
    checks = Counter()
    for degree in (1, 2, 3, 17, 35):
        for _ in range(12):
            d = [rng.randrange(4096) for _ in range(degree)] + [1]
            n = [rng.randrange(4096) for _ in range(degree)]
            c = cartier(n, d)
            if square(c) != add(mul(derivative(n), d), mul(n, derivative(d))):
                raise AssertionError("The exact derivative numerator identity failed")
            s = laurent_moments(n, d, 64)
            for branch in (0, 1):
                t = laurent_moments(cartier(n, d, branch), d, 32)
                if t != [F.power(s[2*k+branch], 2048) for k in range(32)]:
                    raise AssertionError("Wrong binary decimation")
                checks["decimated_moments"] += len(t)
            m = [rng.randrange(4096) for _ in range(degree)]
            if residue_pair(c, m, d) != residue_pair(n, mod(square(m), d), d):
                raise AssertionError("Wrong residue-pairing adjoint")
            checks["polynomial_derivative_identities"] += 1
            checks["residue_adjoint_identities"] += 1
    # A retained degree-two nonphysical padding factor: its constant has trace 1.
    q = [3633, 1, 1]
    if F.trace(3633) != 1 or gcd(q, derivative(q)) != [1]:
        raise AssertionError("The source quadratic padding premise changed")
    dirty = [0, 1]
    twelve = iterate(dirty, q, 12)
    if twelve == dirty or iterate(dirty, q, 24) != dirty:
        raise AssertionError("The dirty-padding period breaker failed")
    # The local kernel matters on an arbitrary dirty register, even though a
    # canceled simple-pole numerator can still have period 12.
    repeated = [0, 0, 1]
    if cartier([1], repeated) != [0] or iterate([0, 1], repeated, 12) != [0, 1]:
        raise AssertionError("The repeated-root kernel control failed")
    return dict(checks), dict(
        dirty_padding=dict(D=q, N=dirty, C12N=twelve, C24N=dirty),
        repeated_root=dict(D=repeated, N=[1], CN=[0],
                           canceled_physical_N=[0, 1], C12_canceled_N=[0, 1]))


def native_cases(capture):
    binding_path = COMPETITION / "dqi_research/native_numerator_binding.npz"
    receipt_path = COMPETITION / "dqi_research/native_numerator_verification.json"
    padding_path = COMPETITION / "leaderboard_run/evidence/locator_padding.json"
    if sha(capture) != EXPECTED_CUT_SHA:
        raise ValueError("Native capture differs from the pinned 1536-shot source witness")
    raw = np.frombuffer(Path(capture).read_bytes(), np.uint8).reshape(900, 192)
    bits = np.unpackbits(raw, axis=1, bitorder="little").T.astype(bool)
    binding = np.load(binding_path, allow_pickle=False)
    values = np.broadcast_to(binding["offset"], (1536, 70)).copy()
    for wire, coeff in enumerate(binding["wire_coefficients"]):
        values[bits[:, wire]] ^= coeff
    sys.path.insert(0, str(COMPETITION / "dqi_research"))
    from check_native_physical_roots import physical_data
    _, physical_errors = physical_data(return_amplitudes=True)
    padding = json.loads(padding_path.read_text())["organizer_distribution"]["by_weight"]
    c34 = binding["C34"].tolist()
    records = []
    physical_positions = 0
    nontrivial_padding = 0
    dprime_inverse_breakers = 0
    for shot, v in enumerate(values):
        d = v[:35].tolist() + [1]
        n = v[35:].tolist()
        positions = np.flatnonzero(physical_errors[:, shot])
        roots = [F.exp[int(j)] for j in positions]
        actual_d = mul(root_product(roots), padding[str(len(roots))]["unique_padding_ascending"])
        if d != actual_d:
            raise AssertionError("Source locator did not match physical roots and retained padding")
        expected_n = [0]
        for root, position in zip(roots, positions, strict=True):
            e = int(physical_errors[position, shot])
            w = F.mul(e, F.mul(root, F.mul(evaluate(c34, root), evaluate(c34, root))))
            cofactor, remainder = divmod_poly(d, [root, 1])
            if remainder != [0]:
                raise AssertionError("A physical root is absent from the native locator")
            expected_n = add(expected_n, scale(cofactor, w))
        if add(n, expected_n) != [0]:
            raise AssertionError("Source numerator failed independent physical residue construction")
        if iterate(n, d, 12) != n:
            raise AssertionError("Cartier period 12 failed on a native physical numerator")
        cn = cartier(n, d)
        # Explicitly reject the tempting but wrong identification C(N)=N/D'.
        if mod(add(mul(derivative(d), cn), n), d) != [0]:
            dprime_inverse_breakers += 1
        physical_positions += len(roots)
        nontrivial_padding += len(roots) < 35
        records.append((n, d))
    return records, dict(
        source_parent_kmb_sha256=EXPECTED_PARENT_SHA,
        source_canonical_kmx_sha256=EXPECTED_KMX_SHA,
        capture_sha256=sha(capture), native_cut_after_line=93045000,
        native_numerator_map_sha256=sha(binding_path),
        native_numerator_receipt_sha256=sha(receipt_path),
        native_padding_receipt_sha256=sha(padding_path),
        shots=len(records), physical_root_residue_events=physical_positions,
        nontrivial_padding_cases=nontrivial_padding,
        independent_physical_numerator_checks=len(records),
        C12_physical_period_checks=len(records),
        rejected_C_equals_Dprime_inverse_cases=dprime_inverse_breakers,
        scope="Fixed-mask, zero-HMR native source witness; no full-decoder phase claim")


def check_adjoint_rows(weights):
    """Complete scalar bilinear basis check of the final coefficient receiver."""
    checks = 0
    for branch in (0, 1):
        rows = adjoint_linear_forms(weights, branch)
        for i in range(35):
            for j in range(36):
                # The field product is followed by a coefficient square root.
                # Check all 12 basis directions of the product field element.
                for bit in range(12):
                    product = 1 << bit
                    got = F.trace(F.mul(product, rows[i][j]))
                    expected = 0
                    if (i+j+branch) & 1 and (i+j+branch-1)//2 < 35:
                        expected = F.trace(F.mul(weights[(i+j+branch-1)//2], F.power(product, 2048)))
                    if got != expected:
                        raise AssertionError("Wrong transposed Cartier coefficient receiver")
                    checks += 1
    interpolation_cards()
    return dict(scalar_receiver_basis_checks=checks,
                exact_interpolation_basis_checks=34*34,
                finite_plus_infinity_coefficient_basis_checks=35*35,
                field_product_tensor_basis_checks=12*12,
                proof_scope="Exact field-basis identities underlying arbitrary quantum inputs")


def native_phase_check(records, capture, workdir, weights, branch, first_branch):
    import kickmix as km
    lines, report = phase_circuit(weights, branch, first_branch)
    text = "\n".join(lines) + "\n"
    path = workdir / f"cartier_pair_phase_branches{first_branch}{branch}.kmx"
    path.write_text(text, encoding="utf-8")
    circuit = km.Circuit(text)
    if circuit.operation_statistics().num_toffoli_like != report["operation_counts"].get("CCZ", 0):
        raise AssertionError("Native priced-gate count differs from the emitted CCZ ledger")
    if circuit.num_qubits != 840 or report["operation_counts"].get("HMR", 0):
        raise AssertionError("The phase primitive exceeded its ancilla-free contract")
    if report["operation_counts"].get("CCZ", 0) > 34*2*42:
        raise AssertionError("The exact arithmetic upper bound was exceeded")
    rng = random.Random(202612025 + branch)
    arbitrary = [([rng.randrange(4096) for _ in range(35)],
                  [rng.randrange(4096) for _ in range(35)] + [1]) for _ in range(512)]
    # Include singular locators and the zero numerator; the phase has no
    # squarefreeness or denominator-invertibility premise.
    arbitrary += [([rng.randrange(4096) for _ in range(35)], [0]*35+[1]),
                  ([0]*35, [0]*35+[1]), ([0]*35, [1]+[0]*34+[1])]
    cases = records + arbitrary
    words = np.asarray([d[:35] + n for n, d in cases], dtype=np.uint16)
    values = ((words[:, :, None] >> np.arange(12)) & 1).reshape(len(cases), 840).T.astype(bool)
    sim = km.Simulator(batch_size=len(cases), seed=125691+branch)
    sim.write_across_shots(km.array([km.q(i) for i in range(840)]), values)
    sim.do(circuit)
    output = sim.read_across_shots(km.array([km.q(i) for i in range(840)]))
    expected = np.asarray([coefficient_phase(cartier(cartier(n, d, first_branch), d, branch), weights)
                           for n, d in cases], dtype=bool)
    actual = sim.read_phase_flipped_across_shots()
    if not np.array_equal(values, output) or not np.array_equal(expected, actual):
        raise AssertionError("Native Cartier phase or input restoration failed")
    # A single deleted charged phase must be detected on the same mixed domain.
    mutated = lines.copy()
    deleted = next(i for i, line in enumerate(mutated) if line.startswith("CCZ "))
    mutated.pop(deleted)
    wrong = km.Simulator(batch_size=len(cases), seed=125691+branch)
    wrong.write_across_shots(km.array([km.q(i) for i in range(840)]), values)
    wrong.do(km.Circuit("\n".join(mutated)))
    rejected = int(np.count_nonzero(wrong.read_phase_flipped_across_shots() != expected))
    if not rejected:
        raise AssertionError("The deleted-phase mutation was not detected")
    # Apply the actual emitted phase on the 900 original native wires, through
    # a completely checked affine basis change, rather than only replaying
    # already-converted D,N arrays.
    binding = np.load(COMPETITION / "dqi_research/native_numerator_binding.npz", allow_pickle=False)
    wrapped, wrapper_report = native_affine_wrapper(lines, binding)
    wrapped_path = workdir / f"cartier_native_phase_branches{first_branch}{branch}.kmx"
    wrapped_path.write_text("\n".join(wrapped) + "\n", encoding="utf-8")
    native_program = km.Circuit.from_file(str(wrapped_path))
    native_bits = np.unpackbits(np.frombuffer(Path(capture).read_bytes(), np.uint8).reshape(900, 192),
                               axis=1, bitorder="little").astype(bool)
    native_sim = km.Simulator(batch_size=len(records), seed=125691+branch)
    native_sim.write_across_shots(km.array([km.q(i) for i in range(900)]), native_bits)
    native_sim.do(native_program)
    after = native_sim.read_across_shots(km.array([km.q(i) for i in range(900)]))
    if not np.array_equal(after, native_bits) or not np.array_equal(
            native_sim.read_phase_flipped_across_shots(), expected[:len(records)]):
        raise AssertionError("The complete physical-wire phase wrapper failed")
    wrapper_report.update(circuit_sha256=sha(wrapped_path), instructions=len(native_program),
                          native_priced_CCX_CCZ=int(native_program.operation_statistics().num_toffoli_like),
                          native_phase_errors=0, native_value_errors=0, trajectories=len(records))
    # Lists of all bank wires are already bound in the NPZ; report their digest
    # and the untouched-wire set instead of duplicating 840 integers.
    physical = wrapper_report.pop("source_bank_wires")
    wrapper_report["source_bank_wire_order_sha256"] = hashlib.sha256(
        np.asarray(physical, dtype="<u2").tobytes()).hexdigest()
    report.update(circuit_sha256=sha(path), native_extension=km.__file__,
                  native_extension_sha256=sha(km.__file__),
                  module_version=getattr(km, "__version__", None),
                  source_native_cases=len(records), arbitrary_and_singular_cases=len(arbitrary),
                  trajectories=len(cases), value_errors=0, phase_errors=0,
                  deleted_CCZ_mutation_errors=rejected,
                  physical_native_wrapper=wrapper_report,
                  native_priced_CCX_CCZ=int(circuit.operation_statistics().num_toffoli_like))
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capture", type=Path)
    parser.add_argument("--workdir", type=Path)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--api-only", action="store_true",
                        help="Run only the bounded branch/sentinel malformed-input checks")
    args = parser.parse_args()
    api = api_boundary_checks()
    if args.api_only:
        result = dict(status="PASS", checks=api,
                      cartier_source_sha256=sha(Path(__file__).with_name("cartier.py")),
                      verifier_source_sha256=sha(Path(__file__)),
                      native_circuits_rerun=False,
                      scope="API rejection guards only; accepted circuit-emission algebra and gate sequences unchanged")
        args.receipt.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
        print(json.dumps(result, indent=2))
        return
    if args.capture is None or args.workdir is None:
        parser.error("--capture and --workdir are required unless --api-only is supplied")
    args.workdir.mkdir(parents=True, exist_ok=True)
    started = time.time()
    algebra, breakers = polynomial_checks()
    print("exact polynomial identities passed", flush=True)
    cases, source = native_cases(args.capture)
    print("native physical chart checked", flush=True)
    rng = random.Random(749217)
    weights = [rng.randrange(4096) for _ in range(35)]
    basis = check_adjoint_rows(weights)
    phases = []
    for first_branch in (0, 1):
        for branch in (0, 1):
            phases.append(native_phase_check(cases, args.capture, args.workdir, weights, branch, first_branch))
            print(f"native branches {first_branch}{branch} phase passed", flush=True)
    result = dict(status="PASS", algebra=algebra, exact_basis_checks=basis,
                  source=source, phase_primitives=phases, breakers=breakers,
                  wall_seconds=time.time()-started,
                  scope="Source-bound Cartier algebra and two-step coefficient phase; no portfolio gain or complete arbitrary-mask observer")
    args.receipt.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
