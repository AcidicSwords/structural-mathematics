"""Check the native locator against independently sampled organizer syndromes and error locations."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import tempfile
import numpy as np

from native_physical_field import host_tables


SHOTS = 1536
CUT = 99_790_899


def physical_data(return_amplitudes=False):
    """Reproduce the organizer's syndrome and error-location samples at the fixed physical witness seed."""
    powers, logs = host_tables()
    rng = np.random.default_rng(67341260)
    k = np.arange(36, dtype=float)
    off = np.sqrt(k[1:] * (4095 - k[1:] + 1))
    diagonal_scale = (4096 - 2 * 2016) / np.sqrt(2016 * (4096 - 2016))
    _, eigenvectors = np.linalg.eigh(np.diag(k * diagonal_scale) + np.diag(off, 1) + np.diag(off, -1))
    weights = np.abs(eigenvectors[:, -1])
    probabilities = (weights / np.linalg.norm(weights)) ** 2
    syndrome = np.zeros((SHOTS, 70), dtype=np.uint16)
    support = np.zeros((4095, SHOTS), dtype=bool)
    amplitudes = np.zeros((4095, SHOTS), dtype=np.uint16) if return_amplitudes else None
    rows = np.arange(1, 71)[:, None]
    for start in range(0, SHOTS, 256):
        sizes = rng.choice(len(probabilities), size=256, p=probabilities)
        rng.integers(0, 4095, size=(256, 4095), endpoint=True, dtype=np.int64)
        for j in np.flatnonzero(sizes):
            size = int(sizes[j])
            positions = rng.choice(4095, size=size, replace=False)
            values = rng.integers(1, 4095, size=size, endpoint=True, dtype=np.int64)
            support[positions, start + j] = True
            if return_amplitudes:
                amplitudes[positions, start + j] = values
            syndrome[start + j] = np.bitwise_xor.reduce(powers[(logs[values][None, :] + positions * rows) % 4095], axis=1)
    inputs = ((syndrome[:, :, None] >> np.arange(12)) & 1).reshape(SHOTS, 840).T.astype(bool)
    digest = hashlib.sha256(np.packbits(inputs, axis=1, bitorder="little").tobytes()).hexdigest()
    if digest != "6d2a5900224e575efd94264f23848313ac031f6f3dcaff77dafe010d89971ccc":
        raise ValueError("The sampled syndromes differ from the organizer replay")
    return (inputs, amplitudes) if return_amplitudes else (inputs, support)


def kickmix_values(parent, inputs, cut=CUT):
    import kickmix as km
    from check_native_width import write_basis_projection
    with tempfile.TemporaryDirectory() as temp:
        projection = Path(temp) / "locator-cut.kmx"
        wire_ids = write_basis_projection(parent, projection, cut=cut)
        circuit = km.Circuit.from_file(str(projection))
    simulator = km.Simulator(batch_size=SHOTS, seed=12345)
    simulator.write_across_shots(km.array([km.q(i) for i in wire_ids]), inputs)
    simulator.do(circuit)
    return simulator.read_across_shots(km.array([km.q(i) for i in range(900)]))


def audit(binding, parent, captured):
    inputs, support = physical_data()
    if captured:
        packed = np.frombuffer(captured.read_bytes(), dtype=np.uint8).reshape(900, SHOTS // 8)
        values = np.unpackbits(packed, axis=1, bitorder="little").astype(bool)
    else:
        values = kickmix_values(parent, inputs)
    data = np.load(binding, allow_pickle=False)
    powers, logs = host_tables()
    positions = data["host_positions"]
    field_points = powers[positions]
    coefficients = np.broadcast_to(data["host_zero_input_coefficients"], (SHOTS, 36)).copy()
    for wire, direction in enumerate(data["host_wire_coefficients"]):
        if np.any(direction):
            coefficients[values[wire], :35] ^= direction
    errors = hits = 0
    for start in range(0, SHOTS, 32):
        batch = coefficients[start:start + 32]
        evaluations = np.zeros((len(batch), len(positions)), dtype=np.uint16)
        for column in batch.T[::-1]:
            nonzero = evaluations != 0
            evaluations = np.where(nonzero, powers[(logs[evaluations] + logs[field_points]) % 4095], 0).astype(np.uint16)
            evaluations ^= column[:, None]
        predicted = evaluations == 0
        hits += int(np.count_nonzero(predicted))
        errors += int(np.count_nonzero(predicted ^ support[positions, start:start + len(batch)].T))
    if errors:
        raise ValueError(f"{errors} mismatches between the native monic locator and organizer error positions")
    return dict(organizer_shots=SHOTS, organizer_seed=67341260, syndrome_words=SHOTS * 70,
                physical_wires=900, cut_after_kmx_line=CUT, scanned_positions=len(positions),
                compared_site_indicators=SHOTS * len(positions), true_root_events=hits,
                indicator_mismatches=errors, full_organizer_error_positions=int(support.sum()),
                physical_state_sha256=hashlib.sha256(np.packbits(values, axis=1, bitorder="little").tobytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binding", type=Path)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--parent-kmx", type=Path)
    modes.add_argument("--native-cut-values", type=Path, help="900 physical rows of 1,536 little-endian packed shots")
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    result = json.dumps(audit(args.binding, args.parent_kmx, args.native_cut_values), indent=2) + "\n"
    if args.receipt:
        with args.receipt.open("w", encoding="utf-8", newline="\n") as output:
            output.write(result)
    print(result, end="")
