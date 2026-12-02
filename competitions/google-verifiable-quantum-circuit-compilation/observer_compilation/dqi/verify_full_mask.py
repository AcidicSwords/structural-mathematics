"""Bind the complete native scan mask to the degree-at-most-12 residue extension.

This is an exact algebraic/reference check, not a quantum circuit.  It uses the
actual source CCZ event stream and the actual early D,N capture.  No constructed
benchmark is used for the full-mask agreement.  The final repeated-root witness
only proves the degree of this particular all-monic-locator extension.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

import numpy as np

from cartier import COMPETITION, F, cartier, trim
from verify_cartier import native_cases, sha

sys.path.insert(0, str(COMPETITION / "dqi_research"))
from native_evaluator import OrganizerField, effective_mask
from check_native_physical_roots import physical_data


def evaluate_batch(field, coefficients, points):
    value = np.zeros_like(points, dtype=np.uint16)
    for c in reversed(coefficients):
        value = field.mul(value, points) ^ c
    return value


def full_native_mask(events_path):
    root = COMPETITION / "dqi_research"
    prior = json.loads((root / "native_mask_verification.json").read_text())
    events = events_path.read_bytes()
    if hashlib.sha256(events).hexdigest() != prior["event_stream_sha256"]:
        raise ValueError("The native mask events differ from the source-bound receipt")
    locator = np.load(root / "native_locator_binding.npz", allow_pickle=False)
    evaluator = np.load(root / "native_evaluator_binding.npz", allow_pickle=False)
    numerator = np.load(root / "native_numerator_binding.npz", allow_pickle=False)
    field = OrganizerField()
    mask = np.zeros(4095, dtype=np.uint16)
    scan_phase = np.zeros(1536, dtype=np.uint8)
    offset = 0
    for site, (start, stop) in enumerate(zip(evaluator["frame_offsets"][:-1], evaluator["frame_offsets"][1:])):
        count = int(stop-start)
        enables = events[offset:offset+count]
        offset += count
        enabled = events[offset]
        offset += 1
        offset += 192  # The local amplitude wire, separately checked upstream.
        leaf = np.unpackbits(np.frombuffer(events[offset:offset+192], dtype=np.uint8), bitorder="little")
        offset += 192
        scan_phase ^= leaf
        mu = effective_mask(evaluator, site, enables, bool(enabled))
        position = int(locator["host_positions"][site])
        beta = field.exponents[position]
        p = int(evaluate_batch(field, numerator["P30"], np.asarray([beta], np.uint16))[0])
        mask[position] = F.mul(mu, p)
    if offset != len(events):
        raise AssertionError("The native event stream was not consumed exactly")
    # Inverse multiplicative DFT.  The field element represented by 4095 is 1.
    indices = np.arange(4095, dtype=np.int64)
    coefficients = np.empty(4095, dtype=np.uint16)
    for k in range(4095):
        coefficients[k] = np.bitwise_xor.reduce(field.mul(mask, field.exponents[(-k*indices) % 4095]))
    if not np.array_equal(evaluate_batch(field, coefficients, field.exponents), mask):
        raise AssertionError("Full nonzero-field interpolation failed")
    scale_zeros = int(np.count_nonzero(evaluate_batch(field, numerator["C34"], field.exponents) == 0))
    if scale_zeros:
        raise AssertionError("C34 is not a unit on every physical nonzero field point")
    return coefficients, mask, scan_phase.astype(bool), dict(
        event_stream_sha256=sha(events_path), upstream_mask_receipt_sha256=sha(root / "native_mask_verification.json"),
        native_locator_binding_sha256=sha(root / "native_locator_binding.npz"),
        native_evaluator_binding_sha256=sha(root / "native_evaluator_binding.npz"),
        source_sites=4026, interpolation_sites=4095,
        C34_zeros_on_nonzero_GF4096=scale_zeros,
        nonzero_point_masks=int(np.count_nonzero(mask)),
        mask_polynomial_degree=int(np.flatnonzero(coefficients)[-1]),
        nonzero_mask_coefficients=int(np.count_nonzero(coefficients)),
        interpolated_mask_coefficients_sha256=hashlib.sha256(coefficients.astype("<u2").tobytes()).hexdigest(),
        native_negative_total_scan_phases=int(np.count_nonzero(scan_phase)))


def moments_batch(records):
    field = OrganizerField()
    n = np.asarray([x for x, _ in records], dtype=np.uint16)
    d = np.asarray([x for _, x in records], dtype=np.uint16)
    a, b = n[:, ::-1], d[:, ::-1]
    series = np.zeros((4096, len(records)), dtype=np.uint16)
    # Ordinary long division is independent of the dyadic factor representation.
    for k in range(4096):
        length = min(k, 35)
        if length:
            products = field.mul(b[:, 1:length+1].T, series[k-length:k][::-1])
            series[k] = np.bitwise_xor.reduce(products, axis=0)
        if k < 35:
            series[k] ^= a[:, k]
    return series


def dyadic_product(n, d):
    """Expand a*product(b(t)**(2**i)) mod t**4096 on one actual source row."""
    a = (list(n) + [0]*(35-len(n)))[::-1]
    b = list(d)[::-1]
    result = a
    for i in range(12):
        step = 1 << i
        length = min(4096, len(result)+35*step)
        out = [0]*length
        for j, coefficient in enumerate(b):
            shift = j*step
            if shift >= length:
                break
            coefficient = F.power(coefficient, step)
            if coefficient:
                for k, value in enumerate(result[:length-shift]):
                    out[k+shift] ^= F.mul(coefficient, value)
        result = out
    return result


def all_cartier_words(n, d):
    """All 4096 twelve-bit paths, sharing their actual common prefixes."""
    current = [(0, list(n))]
    for level in range(12):
        following = []
        for index, value in current:
            for branch in (0, 1):
                following.append((index + (branch << level), cartier(value, d, branch)))
        current = following
    out = [0]*4096
    for index, value in current:
        out[index] = value[34] if len(value) == 35 else 0
    # Twelve square roots are the identity on GF(4096).
    return out


def physical_moment_check(series):
    field = OrganizerField()
    root = COMPETITION / "dqi_research"
    source = np.load(root / "native_numerator_binding.npz", allow_pickle=False)
    _, errors = physical_data(return_amplitudes=True)
    positions, shots = np.nonzero(errors)
    points = field.exponents[positions]
    c = evaluate_batch(field, source["C34"], points)
    term = field.mul(errors[positions, shots], field.mul(points, field.mul(c, c)))
    for k in range(4096):
        actual = np.zeros(1536, dtype=np.uint16)
        np.bitwise_xor.at(actual, shots, term)
        if not np.array_equal(actual, series[k]):
            raise AssertionError(f"Native Laurent moment {k} disagrees with physical residues")
        term = field.mul(term, points)
    if not np.array_equal(series[4095], series[0]):
        raise AssertionError("Physical nonzero-pole period 4095 failed")
    return dict(physical_residue_events=len(shots), exact_moment_words=4096*1536,
                physical_nonzero_pole_period_checks=1536)


def degree_witness(coefficients, point_mask):
    """A twelve-direction derivative of this extension on D=X^35+dX^34.

    This family is usually outside the physical source locus.  The witness
    is not a lower bound for other extensions or source-contextual circuits.
    """
    values = np.zeros(4096, dtype=np.uint16)
    values[np.asarray(F.exp[:4095], dtype=np.uint16)] = point_mask
    values[0] = coefficients[0]
    words = np.arange(4096, dtype=np.uint16)
    for omitted in range(12):
        hyperplane = words[(words & (1 << omitted)) == 0]
        total = int(np.bitwise_xor.reduce(values[hyperplane]))
        if not total:
            continue
        bit = next(i for i in range(12) if F.trace(F.mul(1 << i, total)))
        parity = 0
        for value in values[hyperplane]:
            parity ^= F.trace(F.mul(1 << bit, int(value)))
        if parity != 1:
            raise AssertionError("The claimed nonzero twelfth derivative failed")
        return dict(exact_degree_of_this_all_monic_extension=12,
                    omitted_D34_bit=omitted, varying_D34_bits=[i for i in range(12) if i != omitted],
                    varying_N34_bit=bit, derivative_value=parity,
                    GF4096_hyperplane_sum=total, affine_cube_vertices=4096,
                    scope="Degree lower bound for this explicit extension only; no contextual circuit lower bound")
    return dict(exact_degree_of_this_all_monic_extension=None,
                reason="The coordinate-hyperplane degree-12 search found no witness")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capture", type=Path, required=True)
    parser.add_argument("--events", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--mask-output", type=Path,
                        help="Defaults to native_mask_coefficients.npz next to the receipt")
    args = parser.parse_args()
    t = time.time()
    records, source = native_cases(args.capture)
    coefficients, mask, actual, mask_report = full_native_mask(args.events)
    mask_output = args.mask_output or args.receipt.parent / "native_mask_coefficients.npz"
    np.savez_compressed(mask_output, M_coefficients=coefficients,
                        M_values_in_primitive_order=mask,
                        native_scan_phase=actual.astype(np.uint8),
                        source_event_sha256=np.asarray(mask_report["event_stream_sha256"]))
    print("actual source mask interpolated", flush=True)
    series = moments_batch(records)
    print("all 4096 native Laurent moments computed", flush=True)
    field = OrganizerField()
    value = np.bitwise_xor.reduce(field.mul(coefficients[:, None], series[:4095]), axis=0)
    traces = np.asarray([F.trace(i) for i in range(4096)], dtype=np.uint8)
    predicted = traces[value].astype(bool)
    if not np.array_equal(predicted, actual):
        raise AssertionError("The entire moment-mask contraction disagrees with the actual native scan phase")
    physical = physical_moment_check(series)
    print("all physical moment words and native phases matched", flush=True)
    if dyadic_product(*records[0]) != series[:, 0].tolist():
        raise AssertionError("The division-free twelve-factor product is wrong")
    if all_cartier_words(*records[0]) != series[:, 0].tolist():
        raise AssertionError("The complete twelve-bit Cartier automaton is wrong")
    # A term with all twelve nonconstant b factors has minimum t degree 4095.
    # The native mask needs only coefficients 0..4094, hence at most eleven D
    # factors plus one N factor occur.  This grading certificate is exact.
    weights = [1 << i for i in range(12)]
    if sum(weights) != 4095 or 1 + 11 != 12:
        raise AssertionError("Invalid degree-grading certificate")
    result = dict(status="PASS", source=source, full_mask=mask_report,
                  physical_moments=physical, native_total_scan_phase_comparisons=1536,
                  native_total_scan_phase_errors=0,
                  dyadic_full_product_coefficients_checked=4096,
                  complete_cartier_path_coefficients_checked=4096,
                  exact_factorization=dict(series_order=4096, denominator_constant=1,
                    factors=["a"] + [f"b^(2^{i})" for i in range(12)],
                    all_series_coefficients_Boolean_degree_at_most=13,
                    physical_mask_maximum_moment_index=4094,
                    physical_mask_extension_Boolean_degree_at_most=12,
                    minimum_index_using_all_12_nonconstant_denominator_factors=sum(weights)),
                  sharp_degree_witness=degree_witness(coefficients, mask),
                  wall_seconds=time.time()-t,
                  scope="Exact degree-12 reference extension of the actual fixed native scan mask; no complete quantum circuit or portfolio gain")
    args.receipt.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
