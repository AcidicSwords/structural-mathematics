"""Transport the recovered monic locator to the organizer's GF(4096) polynomial basis."""
from __future__ import annotations

from math import comb
import numpy as np


def host_tables():
    powers = []
    value = 1
    for _ in range(4095):
        powers.append(value)
        value <<= 1
        if value >> 12:
            value ^= 0x1053
    if value != 1 or len(set(powers)) != 4095:
        raise ValueError("The organizer field generator must be primitive")
    powers = np.asarray(powers, dtype=np.uint16)
    logs = np.zeros(4096, dtype=np.int32)
    logs[powers] = np.arange(4095, dtype=np.int32)
    return powers, logs


def transport(field, sites, units, wire_coefficients, offset):
    """Apply the affine position map β=1848φ(t)+3686 calibrated on 1,536 organizer trajectories."""
    powers, logs = host_tables()
    primitive_image = 3885
    scale, shift = 1848, 3686
    lookup = np.zeros(4096, dtype=np.uint16)
    lookup[field.exponents] = powers[(logs[primitive_image] * np.arange(4095, dtype=np.int32)) % 4095]
    linear = np.array([0], dtype=np.uint16)
    for bit in range(12):
        linear = np.concatenate((linear, linear ^ lookup[1 << bit]))
    if not np.array_equal(lookup, linear):
        raise ValueError("The calibrated isomorphism is not binary linear")

    def mul(x, y):
        return np.where((np.asarray(x) != 0) & (np.asarray(y) != 0),
                        powers[(logs[x] + logs[y]) % 4095], 0).astype(np.uint16)

    def scalar_power(x, n):
        return powers[(int(logs[x]) * n) % 4095]

    def coefficients(rows):
        result = np.zeros_like(rows)
        for k, column in enumerate(rows.T):
            for j in range(k + 1):
                if comb(k, j) & 1:
                    factor = mul(scalar_power(scale, 35 - k), scalar_power(shift, k - j))
                    result[:, j] ^= mul(lookup[column], factor)
        return result

    physical_sites = mul(scale, lookup[sites]) ^ shift
    if len(set(physical_sites.tolist())) != len(sites) or np.any(physical_sites == 0):
        raise ValueError("Each scanned physical position must represent a distinct nonzero field element")
    return dict(native_to_host=lookup, host_wire_coefficients=coefficients(wire_coefficients),
                host_zero_input_coefficients=coefficients(offset[None, :])[0],
                host_site_units=mul(scalar_power(scale, 35), lookup[units]),
                host_positions=logs[physical_sites].astype(np.uint16))
