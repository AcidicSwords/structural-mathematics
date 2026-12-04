"""Full-register DQI phase lookup for arbitrary classical masks on the one-error promise."""

import argparse
import hashlib
import io
import json
from pathlib import Path

import kickmix as km
import numpy as np

from dqi.verify_submission_dqi import FieldTables, ProblemSpecDQI, to_bits, verify
from one_error_quadratic import (
    multiplication_terms,
    register,
    support,
    times,
    write_product,
)

DEGREE = 12
SITES = 4095
SYNDROMES = 70
MEASUREMENT = DEGREE * SITES


def indicators(wires, first_free):
    """Möbius-transform square-free monomials to the complete one-hot address chart."""
    n = 1 << len(wires)
    table = {1 << i: w for i, w in enumerate(wires)}
    table[0] = first_free
    first_free += 1
    prologue = [f"X q{table[0]}"]
    trash = []
    for mask in range(1, n):
        if mask in table:
            continue
        low = mask & -mask
        a, b = table[low], table[mask ^ low]
        table[mask] = first_free
        prologue.append(f"CCX q{a} q{b} q{first_free}")
        trash.append((a, b, first_free))
        first_free += 1
    transform = [
        f"CX q{table[mask | (1 << j)]} q{table[mask]}"
        for j in range(len(wires))
        for mask in range(n)
        if not (mask >> j) & 1
    ]
    clear = transform[::-1]
    for a, b, q in reversed(trash):
        clear += [f"HMR q{q} b{MEASUREMENT}", f"CZ q{a} q{b} if b{MEASUREMENT}"]
    return (
        [table[i] for i in range(n)],
        first_free,
        prologue + transform,
        clear + [f"X q{table[0]}"],
    )


def build(low_bits):
    d = DEGREE
    tables = FieldTables(km.GF2Field(d))
    lines = []
    for i in range(SYNDROMES):
        lines += register(f"S{i}", "q", d * i, d, i)
    for i in range(SITES):
        lines += register(f"E{i}", "b", d * i, d, SYNDROMES + i)
    first = d * SYNDROMES
    words = [list(range(d)), list(range(d, 2 * d))]
    clears = []
    # T_k = S1^(2^k-1). T2, T4, T8, T10, T11 followed by S2*T11^2.
    for left, right, frob in [
        (0, 0, 2),
        (2, 2, 4),
        (3, 3, 16),
        (4, 2, 4),
        (5, 0, 2),
        (6, 1, 2),
    ]:
        target = list(range(first, first + d))
        first += d
        terms = multiplication_terms(tables, words[left], words[right], frob)
        p, c = write_product(terms, target, MEASUREMENT)
        lines.extend(p)
        clears.append(c)
        words.append(target)
    site = words[-1]
    lo, first, p, low_clear = indicators(site[:low_bits], first)
    lines += p
    hi, first, p, high_clear = indicators(site[low_bits:], first)
    lines += p
    selected = list(range(first, first + d))
    comparisons = 0
    conditioned = 0
    for h, guard in enumerate(hi):
        for i, q in enumerate(selected):
            lines.append(f"CCX q{guard} q{i} q{q}")
        for low, lguard in enumerate(lo):
            x = (h << low_bits) | low
            if x == 0:
                continue
            index = int(tables.log[x])
            inv = tables.antilog[-index % SITES]
            for i, q in enumerate(selected):
                value = int(times(tables, 1 << i, inv))
                # Check the multiplier for every native field basis against the
                # independent log table identity x·((2^i)/x) = 2^i.
                if int(times(tables, x, value)) != 1 << i:
                    raise AssertionError("Incorrect mask coordinate transform")
                comparisons += d
                for bit in support(value):
                    lines.append(f"CZ q{q} q{lguard} if b{d * index + bit}")
                    conditioned += 1
        for i, q in enumerate(selected):
            lines += [f"HMR q{q} b{MEASUREMENT}", f"CZ q{guard} q{i} if b{MEASUREMENT}"]
    lines += high_clear + low_clear
    for c in reversed(clears):
        lines += c
    circuit = km.Circuit("\n".join(lines))
    # Public mask bits are read only and measurement writes one private bit.
    return circuit, {
        "checked_site_mask_matrix_entries": comparisons,
        "input_mask_conditions": conditioned,
    }


def syndromes(sites, amplitudes, tables):
    powers = np.arange(1, SYNDROMES + 1)
    site_powers = tables.antilog[(sites[:, None] * powers) % SITES]
    return times(tables, amplitudes[:, None], site_powers)


def basis_pulses(circuit):
    """Check all on-site basis entries and a distinct neighboring mask at each site."""
    tables = FieldTables(km.GF2Field(DEGREE))
    site_count = 32
    qubits = [km.q(i) for i in range(DEGREE * SYNDROMES)]
    work = [km.q(i) for i in range(len(qubits), circuit.num_qubits)]
    basis = np.arange(DEGREE**2)
    amp = 1 << (basis // DEGREE)
    bit = basis % DEGREE
    count = 0
    for start in range(0, SITES, site_count):
        sites = np.arange(start, min(start + site_count, SITES))
        n = len(sites)
        per_site = 2 * len(basis)
        # Each fixed mask pulse is applied at its own site and one other site.
        pos = np.repeat(sites, per_site)
        active = (pos + np.tile(np.repeat([0, 1], len(basis)), n)) % SITES
        bits = np.tile(np.tile(bit, 2), n)
        amplitudes = np.tile(np.tile(amp, 2), n)
        required = ((1 << bits) == amplitudes) & (pos == active)
        unpadded = len(pos)
        size = (unpadded + 63) // 64 * 64
        # Padding only fills unused simulator lanes in the last block.
        index = np.minimum(np.arange(size), unpadded - 1)
        inputs = to_bits(syndromes(pos[index], amplitudes[index], tables), DEGREE)
        mask_ids = DEGREE * active[index] + bits[index]
        ids, inverse = np.unique(mask_ids, return_inverse=True)
        mask_bits = np.zeros((len(ids), size), dtype=bool)
        mask_bits[inverse, np.arange(size)] = 1
        mask_wires = [km.b(int(i)) for i in ids]
        sim = km.Simulator(batch_size=size, debug_print=False, seed=72791 + start)
        sim.use_same_registers_as(circuit)
        sim.write_across_shots(qubits, inputs)
        sim.write_across_shots(mask_wires, mask_bits)
        sim.do(circuit)
        if (
            np.any(sim.read_phase_flipped_across_shots() != required[index])
            or np.any(sim.read_across_shots(qubits) != inputs)
            or np.any(sim.read_across_shots(mask_wires) != mask_bits)
            or np.any(sim.read_across_shots(work))
        ):
            raise AssertionError(
                f"Native impulse or restoration failure at site {start}"
            )
        count += unpadded
    return dict(
        all_site_amplitude_mask_basis_entries=SITES * DEGREE**2,
        neighboring_mask_zero_entries=SITES * DEGREE**2,
        native_trajectories=count,
        phase_errors=0,
        value_errors=0,
    )


def replay(circuit, record, emit=None):
    tables = FieldTables(km.GF2Field(DEGREE))
    data = io.BytesIO()
    circuit.to_file(data, format="kmb")
    if emit:
        emit.write_bytes(data.getvalue())
    # One dense, independently sampled full public mask per site. Nonzero
    # amplitudes cover the entire field multiplicative group across the sweep.
    rng = np.random.default_rng(720361)
    positions = np.arange(4096) % SITES
    amps = np.concatenate((rng.permutation(np.arange(1, 4096)), [0]))
    masks = rng.integers(0, 4096, size=(4096, SITES), dtype=np.uint16)
    inputs = syndromes(positions, amps, tables)
    expected = np.array(
        [int(x).bit_count() % 2 for x in amps & masks[np.arange(len(amps)), positions]],
        dtype=bool,
    )
    spec = ProblemSpecDQI.benchmark_instance(num_shots=len(amps))
    report = verify(
        circuit,
        spec,
        seed=79207,
        batch_size=128,
        max_workers=1,
        shots=(inputs, masks, expected),
    )
    if report["status"] != "PASS" or report["value_errors"] or report["phase_errors"]:
        raise AssertionError(
            f"Organizer verifier rejected the one-error chart: {report}"
        )
    # A directed two-error negative control uses the original 70-word syndromes
    # rather than treating the two leading words as an independently reset oracle.
    sums = np.bitwise_xor.reduce(
        syndromes(np.array([0, 1]), np.array([1, 1]), tables), axis=0
    )
    ds = np.tile(sums, (64, 1))
    mask = np.zeros((64, SITES), dtype=np.uint16)
    mask[:, 0] = 1
    sb = to_bits(ds, DEGREE)
    eb = to_bits(mask, DEGREE)
    qs = [km.q(i) for i in range(DEGREE * SYNDROMES)]
    bs = [km.b(i) for i in range(MEASUREMENT)]
    work = [km.q(i) for i in range(len(qs), circuit.num_qubits)]
    sim = km.Simulator(
        batch_size=64, debug_print=False, seed=74039, counting_operations=True
    )
    sim.use_same_registers_as(circuit)
    sim.write_across_shots(qs, sb)
    sim.write_across_shots(bs, eb)
    sim.do(circuit)
    if (
        np.any(sim.read_phase_flipped_across_shots())
        or np.any(sim.read_across_shots(qs) != sb)
        or np.any(sim.read_across_shots(bs) != eb)
        or np.any(sim.read_across_shots(work))
    ):
        raise AssertionError(
            "Unexpected directed control or failure to restore the interface"
        )
    return {
        "full_syndrome_input_wires": len(qs),
        "full_circuit_wires": circuit.num_qubits,
        "workspace_wires": len(work),
        "active_wires_including_workspace": record["active_syndrome_wires"] + len(work),
        "classical_mask_bits": len(bs),
        "distinct_tested_nonzero_sites": SITES,
        "supplied_test_weights": [0, 1],
        "independent_dense_masks": len(masks),
        "operations": dict(circuit.operation_statistics()),
        "sha256": hashlib.sha256(data.getvalue()).hexdigest(),
        **record,
        "organizer_conditional_replay": {
            k: report[k]
            for k in (
                "status",
                "score",
                "verified_shots",
                "value_errors",
                "phase_errors",
                "toffoli_count",
                "num_qubits",
            )
        },
        "weight_two_counterexample": {
            "positions": [0, 1],
            "values": [1, 1],
            "only_nonzero_mask": {"0": 1},
            "required": 1,
            "observed": 0,
            "native_shots": 64,
            "public_registers_preserved": True,
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--low-bits", type=int, choices=range(1, 12), default=7)
    parser.add_argument("--emit", type=Path)
    args = parser.parse_args()
    circuit, record = build(args.low_bits)
    record.update(
        low_address_bits=args.low_bits,
        high_address_bits=DEGREE - args.low_bits,
        active_syndrome_wires=2 * DEGREE,
    )
    print(json.dumps(replay(circuit, record, args.emit), indent=2))
