"""Compile the weight-zero-or-one DQI phase as a diagonal Clifford on syndrome wires."""

import argparse
import hashlib
import io
import json

import kickmix as km
import numpy as np

from dqi.dqi_reference_circuit import build_reference_circuit
from dqi.verify_submission_dqi import FieldTables, ProblemSpecDQI, to_bits, verify


def times(tables, a, b):
    product = tables.antilog[(tables.log[a] + tables.log[b]) % tables.order]
    return np.where((np.asarray(a) != 0) & (np.asarray(b) != 0), product, 0)


def traces(tables):
    x = np.arange(tables.order + 1)
    result = np.zeros_like(x)
    for _ in range(tables.degree):
        result ^= x
        x = times(tables, x, x)
    if np.any(result > 1):
        raise ValueError("Invalid absolute field trace")
    return result


def register(name, kind, start, width, number):
    return [f"APPEND_TO_REGISTER {kind}{start + j} r{number}" for j in range(width)] + [
        f'REGISTER r{number} "{name}"'
    ]


def circuit_lines(tables, coefficients, mask_bit=None):
    d = tables.degree
    c1, c2, c3 = coefficients
    trace = traces(tables)
    suffix = "" if mask_bit is None else f" if b{mask_bit}"
    lines = []
    for i in range(d):
        for offset, c in ((0, c1), (d, c2)):
            if trace[times(tables, c, 1 << i)]:
                lines.append(f"Z q{offset + i}" + suffix)
        for j in range(d):
            if trace[times(tables, c3, times(tables, 1 << i, 1 << j))]:
                lines.append(f"CZ q{i} q{d + j}" + suffix)
    return lines


def small_circuit(tables):
    lines = register("S0", "q", 0, 2, 0) + register("S1", "q", 2, 2, 1)
    for site in range(3):
        lines.extend(register(f"E{site}", "b", 2 * site, 2, 2 + site))
    trace = traces(tables)
    terms = []
    for site in range(3):
        for b in range(2):
            # Convert the ordinary bit mask to its trace-dual field element.
            dual = next(
                c
                for c in range(4)
                if all(trace[times(tables, c, a)] == ((a >> b) & 1) for a in range(4))
            )
            c1 = int(times(tables, dual, tables.antilog[-site % 3]))
            c2 = int(times(tables, dual, tables.antilog[-2 * site % 3]))
            c3 = int(times(tables, dual, dual))
            terms.append([c1, c2, c3])
            lines += circuit_lines(tables, (c1, c2, c3), 2 * site + b)
    return km.Circuit("\n".join(lines)), terms


def hash_circuit(circuit):
    stream = io.BytesIO()
    circuit.to_file(stream, format="kmb")
    return hashlib.sha256(stream.getvalue()).hexdigest()


def small_test():
    tables = FieldTables(km.GF2Field(2))
    circuit, terms = small_circuit(tables)
    small = ProblemSpecDQI.benchmark_instance(m=3, n=2, degree=2, num_shots=640)
    pairs = []
    masks = []
    phases = []
    for site, amplitude in [(-1, 0)] + [(j, a) for j in range(3) for a in range(1, 4)]:
        syndrome = (
            [0, 0]
            if amplitude == 0
            else [
                int(times(tables, amplitude, tables.antilog[(site * i) % 3]))
                for i in (1, 2)
            ]
        )
        for mask in range(64):
            words = [mask >> (2 * j) & 3 for j in range(3)]
            pairs.append(syndrome)
            masks.append(words)
            phases.append(0 if site < 0 else (words[site] & amplitude).bit_count() % 2)
    if len(set(map(tuple, pairs))) != 10:
        raise ValueError("Syndrome collisions in the one-error chart")
    shots = (np.array(pairs), np.array(masks), np.array(phases, dtype=bool))
    # Triplicate the exhaustive domain to run the unmodified organizer's
    # confidence gate at its default log2_delta=-128.
    repeated = tuple(np.concatenate([x, x, x], axis=0) for x in shots)
    reference = build_reference_circuit(m=3, n=2, degree=2)
    measured = {}
    for name, c in (("quadratic", circuit), ("organizer_reference", reference)):
        metrics = verify(
            c, small, seed=6103, batch_size=64, shots=repeated, max_workers=1
        )
        measured[name] = {
            k: metrics[k]
            for k in (
                "status",
                "score",
                "verified_shots",
                "value_errors",
                "phase_errors",
                "toffoli_count",
                "num_qubits",
            )
        }
        measured[name]["static_toffoli_like"] = int(
            c.operation_statistics().num_toffoli_like
        )
        measured[name]["circuit_sha256"] = hash_circuit(c)
    # Independent, unreplicated run also checks the full classical input exactly.
    sim = km.Simulator(
        batch_size=640, debug_print=False, counting_operations=True, seed=56021
    )
    sim.use_same_registers_as(circuit)
    qubits = [km.q(i) for i in range(4)]
    classical = [km.b(i) for i in range(6)]
    sb = to_bits(shots[0], 2)
    eb = to_bits(shots[1], 2)
    sim.write_across_shots(qubits, sb)
    sim.write_across_shots(classical, eb)
    sim.do(circuit)
    if not (
        np.array_equal(sim.read_phase_flipped_across_shots(), shots[2])
        and np.array_equal(sim.read_across_shots(qubits), sb)
        and np.array_equal(sim.read_across_shots(classical), eb)
    ):
        raise AssertionError(
            "Exhaustive phase, syndrome or classical-mask check failed"
        )
    enc = [c1 | c2 << 2 | c3 << 4 for c1, c2, c3 in terms]
    span = {0}
    for x in enc:
        span |= {v ^ x for v in span}
    if (
        len(span) != 64
        or circuit.num_qubits != 4
        or circuit.operation_statistics().num_toffoli_like != 0
    ):
        raise AssertionError("Observer basis or circuit resource certificate failed")
    return dict(
        field_order=4,
        weight_limit=1,
        syndromes=10,
        classical_masks=64,
        exhaustive_trajectories=640,
        mask_and_syndrome_preserved=True,
        coefficient_triples=terms,
        phase_family_dimension=6,
        operations=dict(circuit.operation_statistics()),
        runs=measured,
    )


def large_test():
    d = 12
    tables = FieldTables(km.GF2Field(d))
    sites = tables.antilog
    trace = traces(tables)
    c = 1
    lines = register("S0", "q", 0, d, 0) + register("S1", "q", d, d, 1)
    lines += circuit_lines(tables, (0, 0, c))
    circuit = km.Circuit("\n".join(lines))
    cubes = times(tables, sites, times(tables, sites, sites))
    mask = np.zeros(tables.order, dtype=np.int64)
    for i in range(d):
        v = 1 << i
        mask |= trace[times(tables, c, times(tables, cubes, times(tables, v, v)))] << i
    parity = np.array([i.bit_count() % 2 for i in range(1 << d)], dtype=bool)
    width = tables.order
    total = 1 + width**2
    qs = [km.q(j) for j in range(2 * d)]
    for start in range(0, total, 65536):
        count = min(total - start, 65536)
        padded = ((count + 63) // 64) * 64
        idx = np.minimum(start + np.arange(padded), total - 1)
        site = np.maximum(idx - 1, 0) // width
        a = np.where(idx == 0, 0, (idx - 1) % width + 1)
        x = sites[site]
        s1 = times(tables, a, x)
        s2 = times(tables, s1, x)
        sb = to_bits(np.stack((s1, s2), axis=1), d)
        sim = km.Simulator(
            batch_size=padded, debug_print=False, seed=9104, counting_operations=True
        )
        sim.use_same_registers_as(circuit)
        sim.write_across_shots(qs, sb)
        sim.do(circuit)
        if np.any(sim.read_across_shots(qs) != sb) or np.any(
            sim.read_phase_flipped_across_shots() != parity[a & mask[site]]
        ):
            raise AssertionError(f"Weight-one failure at block {start}")
    # Find a constructive weight-two witness showing the promise in this test.
    mismatch = None
    for j in range(1, 12):
        for b in range(1, 32):
            x = int(sites[j])
            s1 = 1 ^ int(times(tables, b, x))
            s2 = 1 ^ int(times(tables, b, times(tables, x, x)))
            polynomial = int(trace[times(tables, c, times(tables, s1, s2))])
            required = int(parity[1 & mask[0]] ^ parity[b & mask[j]])
            if polynomial != required:
                mismatch = dict(
                    positions=[0, j],
                    amplitudes=[1, b],
                    polynomial=polynomial,
                    required=required,
                )
                break
        if mismatch:
            break
    if mismatch is None:
        raise AssertionError("Expected a cross-term counterexample")
    return dict(
        field_order=4096,
        weight_limit=1,
        fixed_quadratic_trace_coefficient=c,
        sites=4095,
        nonzero_amplitudes=4095,
        exhaustive_trajectories=total,
        phase_errors=0,
        value_errors=0,
        qubits=circuit.num_qubits,
        static_toffoli_like=int(circuit.operation_statistics().num_toffoli_like),
        circuit_sha256=hash_circuit(circuit),
        operations=dict(circuit.operation_statistics()),
        two_error_counterexample=mismatch,
    )


def field_power(tables, values, exponent):
    return np.where(
        values == 0, 0, tables.antilog[(tables.log[values] * exponent) % tables.order]
    )


def support(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def karatsuba(left, right):
    if len(left) == 1:
        return [(left[0], right[0], 1)] if left[0] and right[0] else []
    split = (len(left) + 1) // 2
    lo, hi = left[:split], left[split:]
    rlo, rhi = right[:split], right[split:]
    hi = hi + [0] * (split - len(hi))
    rhi = rhi + [0] * (split - len(rhi))
    low = karatsuba(lo, rlo)
    high = karatsuba(hi, rhi)
    middle = karatsuba(
        [a ^ b for a, b in zip(lo, hi)], [a ^ b for a, b in zip(rlo, rhi)]
    )
    return (
        [(a, b, v ^ (v << split)) for a, b, v in low]
        + [(a, b, (v << split) ^ (v << (2 * split))) for a, b, v in high]
        + [(a, b, v << split) for a, b, v in middle]
    )


def multiplication_terms(tables, source, factor, frobenius):
    d = len(source)
    squares = [int(field_power(tables, 1 << i, frobenius)) for i in range(d)]
    left = [
        sum(1 << q for q, sq in zip(source, squares) if sq >> j & 1) for j in range(d)
    ]
    right = [1 << q for q in factor]
    decomposition = karatsuba(left, right)
    # Padding an odd split can introduce terms above degree 2d-2 that cancel.
    top = max(mask.bit_length() for _, _, mask in decomposition)
    reduced = [int(field_power(tables, 2, k)) for k in range(top)]
    if reduced[:d] != [1 << i for i in range(d)]:
        raise ValueError("The polynomial basis of the native field changed")
    terms = {}
    for x, y, v in decomposition:
        pair = tuple(sorted((x, y)))
        value = 0
        for k in support(v):
            value ^= reduced[k]
        terms[pair] = terms.get(pair, 0) ^ value
    return terms


def parity_controls(left, right):
    a = next(support(left))
    pre = [f"CX q{i} q{a}" for i in support(left ^ (1 << a))]
    if left == right:
        return pre, [a]
    touched = (right >> a) & 1
    other = right ^ left if touched else right
    b = next(support(other))
    pre += [f"CX q{i} q{b}" for i in support(other ^ (1 << b))]
    if touched:
        pre.append(f"CX q{a} q{b}")
    return pre, [a, b]


def write_product(terms, dest, measurement_bit):
    d = len(dest)
    lines = []
    uncompute = [[] for _ in range(d)]
    for controls, coefficient in sorted(terms.items()):
        targets = [dest[i] for i in range(d) if coefficient >> i & 1]
        if not targets:
            continue
        pre, controls = parity_controls(*controls)
        operands = " ".join(f"q{q}" for q in controls)
        pivot = targets[0]
        fanout = [f"CX q{pivot} q{q}" for q in targets[1:]]
        gate = "CCX" if len(controls) == 2 else "CX"
        lines += (
            pre + fanout + [f"{gate} {operands} q{pivot}"] + fanout[::-1] + pre[::-1]
        )
        phase = "CZ" if len(controls) == 2 else "Z"
        for i in range(d):
            if coefficient >> i & 1:
                uncompute[i].extend(
                    pre + [f"{phase} {operands} if b{measurement_bit}"] + pre[::-1]
                )
    clear = [
        line
        for i, qubit in enumerate(dest)
        for line in [f"HMR q{qubit} b{measurement_bit}", *uncompute[i]]
    ]
    return lines, clear


def seventh_circuit(tables, use_karatsuba=False, adjacent=False):
    # Every syndrome wire outside these words has the identity action.
    d = tables.degree
    lines = []
    names = ("S7", "S8") if adjacent else ("S1", "S70", "S41")
    steps = (
        [(0, 0, 2), (2, 2, 4), (2, 3, 16)]
        if adjacent
        else [(0, 0, 2), (3, 0, 2), (4, 1, 2), (5, 0, 2), (6, 1, 2)]
    )
    for number, name in enumerate(names):
        lines.extend(register(name, "q", number * d, d, number))
    clears = []
    for index, (left, right, frobenius) in enumerate(steps):
        source = list(range(d * left, d * (left + 1)))
        factor = list(range(d * right, d * (right + 1)))
        start = d * (len(names) + index)
        dest = list(range(start, start + d))
        if use_karatsuba:
            terms = multiplication_terms(tables, source, factor, frobenius)
        else:
            terms = {}
            for i, x in enumerate(source):
                for j, y in enumerate(factor):
                    controls = tuple(sorted((1 << x, 1 << y)))
                    coefficient = int(
                        times(tables, field_power(tables, 1 << i, frobenius), 1 << j)
                    )
                    terms[controls] = terms.get(controls, 0) ^ coefficient
        forward, clear = write_product(terms, dest, 0)
        lines.extend(forward)
        clears.append(clear)
    trace = traces(tables)
    for i, x in enumerate(dest):
        for j in range(d):
            if trace[times(tables, 1 << i, 1 << j)]:
                lines.append(f"CZ q{x} q{(len(names) - 1) * d + j}")
    for group in reversed(clears):
        lines.extend(group)
    return km.Circuit("\n".join(lines))


def seventh_test(exhaustive=False, use_karatsuba=False, adjacent=False):
    d = 12
    tables = FieldTables(km.GF2Field(d))
    trace = traces(tables)
    circuit = seventh_circuit(tables, use_karatsuba, adjacent)
    indices, exponents = ([7, 8], [63, 1]) if adjacent else ([1, 70, 41], [58, 5, 1])
    sites = tables.antilog
    powers = field_power(tables, sites, 71)
    masks = np.zeros(tables.order, dtype=np.int64)
    for j in range(d):
        masks |= trace[times(tables, powers, 1 << j)] << j
    if np.any(masks == 0):
        raise AssertionError("Expected a nonzero mask at every site")
    parity = np.array([i.bit_count() % 2 for i in range(4096)], dtype=bool)
    amps = (
        np.arange(1, 4096)
        if exhaustive
        else np.array([1 << i for i in range(d)] + [4095])
    )
    count = 1 + len(amps) * len(sites)
    xp = [field_power(tables, sites, r) for r in indices]
    qs = [km.q(i) for i in range(len(indices) * d)]
    work = [km.q(i) for i in range(len(qs), circuit.num_qubits)]

    def observe(data, expected, salt):
        sb = to_bits(data, d)
        sim = km.Simulator(
            batch_size=len(data), debug_print=False, seed=salt, counting_operations=True
        )
        sim.use_same_registers_as(circuit)
        sim.write_across_shots(qs, sb)
        sim.do(circuit)
        if (
            np.any(sim.read_phase_flipped_across_shots() != expected)
            or np.any(sim.read_across_shots(qs) != sb)
            or np.any(sim.read_across_shots(work))
        ):
            raise AssertionError(
                "Native degree-seven phase, input or workspace mismatch"
            )

    for start in range(0, count, 65536):
        size = min(65536, count - start)
        padded = ((size + 63) // 64) * 64
        idx = np.minimum(start + np.arange(padded), count - 1)
        key = np.maximum(idx - 1, 0)
        site = key // len(amps)
        a = np.where(idx == 0, 0, amps[key % len(amps)])
        data = np.stack([times(tables, a, v[site]) for v in xp], axis=1)
        observe(data, parity[a & masks[site]], 2700 + start)
    for site in range(1, 32):
        for amplitude in range(1, 65):
            s = [1 ^ int(times(tables, amplitude, v[site])) for v in xp]
            product = 1
            for word, power in zip(s, exponents):
                product = times(tables, product, field_power(tables, word, power))
            poly = int(trace[product])
            wanted = int(parity[1 & masks[0]] ^ parity[amplitude & masks[site]])
            if poly != wanted:
                break
        if poly != wanted:
            break
    if poly == wanted:
        raise AssertionError("Missing off-chart witness")
    observe(np.tile(s, (64, 1)), np.full(64, bool(poly)), 8113)
    cube = np.arange(128)
    axes = list(range(6)) if adjacent else [0, 1, 2, 3, 12, 13]
    prefix = [cube & 63] if adjacent else [cube & 15, (cube >> 4) & 3]
    product = 1
    for vals, power in zip(prefix, exponents[:-1]):
        product = times(tables, product, field_power(tables, vals, power))
    for last_bit in range(d):
        third = ((cube >> 6) & 1) << last_bit
        derivative_samples = trace[times(tables, product, third)].astype(bool)
        if np.bitwise_xor.reduce(derivative_samples):
            observe(np.stack([*prefix, third], axis=1), derivative_samples, 38217)
            break
    else:
        raise AssertionError("No nonzero seventh derivative on the selected split axes")
    return dict(
        mode=71,
        field_order=4096,
        syndrome_indices=indices,
        exponents=exponents,
        mask_nonzero_sites=int(np.count_nonzero(masks)),
        product_algorithm="karatsuba" if use_karatsuba else "schoolbook",
        nonzero_amplitudes_per_site=len(amps),
        native_distinct_promised_inputs=count,
        phase_errors=0,
        value_errors=0,
        dirty_workspace=0,
        input_wires=len(qs),
        workspace_wires=len(work),
        qubits=circuit.num_qubits,
        static_toffoli_like=int(circuit.operation_statistics().num_toffoli_like),
        observed_hash=hash_circuit(circuit),
        operations=dict(circuit.operation_statistics()),
        exponent_check=[
            sum(exponents),
            sum(i * e for i, e in zip(indices, exponents)) % 4095,
            (64 * 71) % 4095,
        ],
        ambient_seventh_derivative={
            "wire_directions": [*axes, (len(indices) - 1) * d + last_bit],
            "native_cube_points": 128,
            "xor_of_phase_bits": 1,
        },
        native_weight_two=dict(
            positions=[0, site],
            amplitudes=[1, amplitude],
            observed=poly,
            required=wanted,
            shots=64,
        ),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--full-field",
        action="store_true",
        help="Also exhaust all 4096-field one-error states for a fixed mask",
    )
    parser.add_argument(
        "--degree-seven",
        action="store_true",
        help="Measure a dense mode on every site and an amplitude basis",
    )
    parser.add_argument(
        "--degree-seven-all",
        action="store_true",
        help="Measure that mode on every site and amplitude",
    )
    parser.add_argument(
        "--karatsuba",
        action="store_true",
        help="Use binary Karatsuba products in the degree-seven circuit",
    )
    parser.add_argument(
        "--adjacent",
        action="store_true",
        help="Use the two adjacent syndrome representation",
    )
    args = parser.parse_args()
    result = {"all_masks_gf4": small_test()}
    if args.full_field:
        result["fixed_mask_gf4096"] = large_test()
    if args.degree_seven or args.degree_seven_all:
        result["degree_seven_gf4096"] = seventh_test(
            args.degree_seven_all, args.karatsuba, args.adjacent
        )
    print(json.dumps(result, indent=2))
