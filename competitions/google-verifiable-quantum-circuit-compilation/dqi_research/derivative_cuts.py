"""Test derivative quotients on two physical boundaries of the public Q900 decoder."""

import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import numpy as np
from build_selector import PARENT_TEXT
from check_native_evaluator import circuit_coefficients
from check_native_width import write_basis_projection
from native_evaluator import OrganizerField

f = OrganizerField()


def capture(src, lib, workspace):
    """Run actual value prefixes at fixed public mask and zero HMR outcome on planted syndromes."""
    import kickmix as km

    rng = np.random.default_rng(291163)
    wts = np.repeat(np.arange(36), 4)
    sy = []
    ee = np.zeros((len(wts), 4095), np.uint16)
    for j, w in enumerate(wts):
        kk = rng.choice(4095, int(w), replace=False)
        amps = rng.integers(1, 4096, size=w, dtype=np.uint16)
        ee[j, kk] = amps
        sols = (
            np.zeros(70, np.uint16)
            if not w
            else np.bitwise_xor.reduce(
                f.exponents[
                    (f.logs[amps][None, :] + np.arange(1, 71)[:, None] * kk) % 4095
                ],
                axis=1,
            )
        )
        sy.append(sols)
    raw = (
        ((np.array(sy)[:, :, None] >> np.arange(12)) & 1)
        .reshape(len(wts), 840)
        .T.astype(bool)
    )
    rows = {}
    for k, tag in [(93045000, "early"), (99790899, "late")]:
        file = workspace / (tag + "-projection.kmx")
        inp = write_basis_projection(src, file, cut=k)
        c = km.Circuit.from_file(str(file))
        sim = km.Simulator(batch_size=len(wts), seed=193874)
        sim.write_across_shots(km.array([km.q(i) for i in inp]), raw)
        sim.do(c)
        rows[tag] = sim.read_across_shots(km.array([km.q(i) for i in range(900)])).T
        del c, sim
    z = np.load(lib / "native_numerator_binding.npz")
    early = circuit_coefficients(
        dict(
            host_wire_coefficients=z["wire_coefficients"],
            host_zero_input_coefficients=z["offset"],
        ),
        rows["early"],
    )
    D = circuit_coefficients(np.load(lib / "native_locator_binding.npz"), rows["late"])
    V = circuit_coefficients(
        np.load(lib / "native_evaluator_binding.npz"), rows["late"]
    )
    assert np.array_equal(early[:, :35], D[:, :35])
    return dict(D=D, V=V, N=early[:, 35:], E=ee, weights=wts, P30=z["P30"]), rows[
        "early"
    ]


def divide_polynomials(F, D):
    """Return rowwise quotients and remainders modulo monic D in the organizer field."""
    t = D.shape[1] - 1
    F = F.copy()
    quo = np.zeros((len(D), F.shape[1] - t), np.uint16)
    for i in range(F.shape[1] - 1, t - 1, -1):
        quo[:, i - t] = F[:, i]
        F[:, i - t : i] ^= f.mul(F[:, i, None], D[:, :t])
    return quo, F[:, :t]


def derivative_quotient(D, m):
    """Build G = X^((4095+m)/2) mod D and divide G squared plus X^m by D."""
    b = bin((4095 + m) // 2)[2:]
    j = next(i for i in range(1, len(b) + 1) if int(b[:i], 2) >= 35) - 1
    lead = int(b[:j], 2)
    G = np.zeros((len(D), lead + 1), np.uint16)
    G[:, -1] = 1
    for h in b[j:]:
        shift = int(h)
        F = np.zeros((len(D), 2 * G.shape[1] - 1 + shift), np.uint16)
        F[:, shift::2] = f.power(G, 2)
        _, G = divide_polynomials(F, D)
    F = np.zeros((len(D), max(m + 1, 2 * G.shape[1] - 1)), np.uint16)
    F[:, : 2 * G.shape[1] - 1 : 2] = f.power(G, 2)
    F[:, m] ^= 1
    return divide_polynomials(F, D)


def evaluate(co, points, ix):
    """Use row ix[i] for field evaluation at points[i]."""
    a = np.zeros(len(points), np.uint16)
    for c in co.T[::-1]:
        a = f.mul(a, points) ^ c[ix]
    return a


def square_mod(poly, divisor):
    squared = np.zeros((len(poly), 2 * poly.shape[1] - 1), dtype=np.uint16)
    squared[:, ::2] = f.power(poly, 2)
    return divide_polynomials(squared, divisor)[1]


def conjugate_padding(D, N, V, P30, points, rows, weights):
    """Test the Frobenius coset annihilator with simple or repeated quadratic padding."""
    half = np.zeros((len(D), 33), dtype=np.uint16)
    half[:, 32] = 1
    for _ in range(6):
        half = square_mod(half, D)
    additive = square_mod(half, D)
    additive[:, 1] ^= 1
    square_root = additive ^ half
    dividend = np.zeros((len(D), 69), dtype=np.uint16)
    dividend[:, ::2] = f.power(square_root, 2)
    dividend[:, 1] ^= 1
    quotient, remainder = divide_polynomials(dividend, D)
    scale = evaluate(P30[None, :], points, np.zeros(len(points), dtype=int))
    numerator = f.mul(scale, evaluate(N, points, rows))
    native = evaluate(V, points, rows)
    output = f.mul(numerator, evaluate(quotient, points, rows))
    unit = additive.copy()
    unit[:, 0] ^= 1
    records = []
    for multiplicity in (1, 2):
        if multiplicity == 2:
            product = np.zeros((len(D), 69), dtype=np.uint16)
            for j in range(35):
                product[:, j : j + 35] ^= f.mul(remainder[:, j, None], unit)
            extra, remainder = divide_polynomials(product, D)
            output ^= f.mul(numerator, evaluate(extra, points, rows))
        valid = (remainder == 0).all(axis=1)
        good = valid[rows]
        assert np.array_equal(output[good], native[good])
        records.append(
            dict(
                padding_multiplicity=multiplicity,
                valid_locators=int(valid.sum()),
                root_disagreements=int((output != native).sum()),
                valid_by_weight=[int(valid[weights == w].sum()) for w in range(36)],
            )
        )
    return records


def hasse(coefficients, order):
    """Hasse derivative in characteristic two, using Lucas' parity criterion."""
    result = coefficients[:, order:].copy()
    for degree in range(order, coefficients.shape[1]):
        if degree & order != order:
            result[:, degree - order] = 0
    return result


def check_singular_fibres():
    """Exercise each multiplicity with all 4,096 possible values at the chosen site."""
    beta = np.array([1], dtype=np.uint16)
    row = np.array([0])
    scalars = np.arange(4096, dtype=np.uint16)

    def multiply_linear(poly, root):
        out = np.zeros(len(poly) + 1, dtype=np.uint16)
        out[1:] = poly
        out[:-1] ^= f.mul(poly, root)
        return out

    for h in range(1, 36):
        outside = np.ones(1, dtype=np.uint16)
        for _ in range(35 - h):
            outside = multiply_linear(outside, 2)
        poly = outside.copy()
        for _ in range(h):
            poly = multiply_linear(poly, 1)
        D = poly[None, :]
        derivative = hasse(D, 1)
        if h % 2:
            top = evaluate(hasse(D, h), beta, row)
            jet = evaluate(hasse(derivative, h - 1), beta, row)
            assert top[0] != 0
            assert np.array_equal(f.mul(scalars, top), f.mul(scalars, jet))
            assert len(np.unique(f.mul(scalars, jet))) == len(scalars)
        else:
            lifted = np.zeros(derivative.shape[1] + len(outside) - 1, dtype=np.uint16)
            for j, coefficient in enumerate(outside):
                lifted[j : j + derivative.shape[1]] ^= f.mul(derivative[0], coefficient)
            _, remainder = divide_polynomials(lifted[None, :], D)
            assert not remainder.any()
            delta = evaluate(outside[None, :], beta, row)
            assert len(np.unique(f.mul(scalars, delta))) == len(scalars)
    return dict(multiplicities=35, field_values_per_multiplicity=4096)


def verify(z):
    """Compare the candidate inverse derivative to the two physical coefficient interfaces."""
    D, V, N, E, w, P30 = (z[k] for k in ["D", "V", "N", "E", "weights", "P30"])
    ix = np.repeat(np.arange(len(D)), 4095)
    p = np.tile(f.exponents, len(D))
    roots = evaluate(D, p, ix) == 0
    p = p[roots]
    ix = ix[roots]
    der = D[:, 1:].copy()
    der[:, 1::2] = 0
    derivative = evaluate(der, p, ix)
    simple = derivative != 0
    native = evaluate(V, p, ix)
    pre = f.mul(
        evaluate(N, p, ix), evaluate(P30[None, :], p, np.zeros(len(p), dtype=int))
    )
    assert np.array_equal(f.mul(derivative, native), pre)
    result = {
        "array_sha256": {
            name: hashlib.sha256(np.ascontiguousarray(a).tobytes()).hexdigest()
            for name, a in sorted(z.items())
        },
        "cuts": [93045000, 99790899],
        "native_trajectories": len(w),
        "public_nonzero_sites_tested": len(D) * 4095,
        "simple_roots": int(simple.sum()),
        "nonsimple_roots": int((~simple).sum()),
        "m": {},
        "singular_fibre_controls": check_singular_fibres(),
    }
    result["frobenius_coset"] = conjugate_padding(D, N, V, P30, p, ix, w)
    source_rows, source_sites = np.nonzero(E)
    found = evaluate(D, f.exponents[source_sites], source_rows) == 0
    result["true_support_entries_by_weight"] = [
        int(found[w[source_rows] == weight].sum()) for weight in range(36)
    ]
    multiplicity = np.ones(len(p), dtype=int)
    multiplicity[~simple] = 0
    product = np.zeros((len(N), len(P30) + N.shape[1] - 1), dtype=np.uint16)
    for j, coefficient in enumerate(P30):
        product[:, j : j + N.shape[1]] ^= f.mul(N, coefficient)
    for h in range(2, 36):
        unresolved = multiplicity == 0
        if not unresolved.any():
            break
        leading = evaluate(hasse(D, h), p[unresolved], ix[unresolved])
        found = leading != 0
        indices = np.flatnonzero(unresolved)[found]
        multiplicity[indices] = h
        if h % 2:
            jet = evaluate(hasse(product, h - 1), p[indices], ix[indices])
            assert np.array_equal(jet, f.mul(leading[found], native[indices]))
    assert np.all(multiplicity)
    result["nonzero_root_multiplicities"] = {
        int(h): int((multiplicity == h).sum()) for h in np.unique(multiplicity)
    }
    result["odd_multiplicity_values_checked"] = int(np.sum(multiplicity % 2))
    for m in [1, 35, 65]:
        H, R = derivative_quotient(D, m)
        rprime = R[:, 1:].copy()
        rprime[:, 1::2] = 0
        recovered = f.mul(f.mul(evaluate(H, p, ix), f.power(p, (1 - m) % 4095)), pre)
        discrepancy = f.mul(evaluate(rprime, p, ix), f.power(p, (1 - m) % 4095))
        corrected = f.mul(native, discrepancy ^ 1)
        assert np.array_equal(corrected, recovered)
        multiplier = discrepancy ^ 1
        invertible = multiplier != 0
        assert np.array_equal(
            f.div(recovered[invertible], multiplier[invertible]), native[invertible]
        )
        circ = (R == 0).all(axis=1)
        assert np.array_equal(recovered[circ[ix] & simple], native[circ[ix] & simple])
        physical = padded_locators(f, E) if m == 35 else None
        if physical is not None:
            H1, R1 = derivative_quotient(physical, 35)
            H2, R2 = derivative_quotient(physical, 65)
            assert not R1.any() and not R2.any()
            ii, jj = np.nonzero(E)
            points = f.exponents[jj]
            ds = physical[:, 1:].copy()
            ds[:, 1::2] = 0
            dp = evaluate(ds, points, ii)
            for mm, hh in [(35, H1), (65, H2)]:
                assert np.all(
                    f.mul(
                        f.mul(evaluate(hh, points, ii), dp),
                        f.power(points, (1 - mm) % 4095),
                    )
                    == 1
                )
            result["physical_padded_roots"] = int(len(points))
        result["m"][m] = dict(
            zero_remainder=int(circ.sum()),
            simple_root_mismatches=int((simple & (recovered != native)).sum()),
            invertible_responses=int(invertible.sum()),
            zero_multiplier_responses=int((~invertible).sum()),
            distinct_multipliers=len(np.unique(multiplier)),
            corrected_identity_failures=0,
            zero_remainders_by_weight=[int(circ[w == v].sum()) for v in range(36)],
        )
    return result


def padded_locators(field, E):
    """Build the monic degree-35 locator with a zero for each missing physical error."""
    D = np.zeros((len(E), 36), np.uint16)
    for i, row in enumerate(E):
        pts = field.exponents[np.flatnonzero(row)]
        c = np.ones(1, np.uint16)
        for x in [*pts, *([0] * (35 - len(pts)))]:
            u = np.zeros(len(c) + 1, np.uint16)
            u[:-1] = field.mul(c, x)
            u[1:] ^= c
            c = u
        D[i] = c
    return D


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("parent", type=Path)
    p.add_argument("receipt", type=Path)
    args = p.parse_args()
    with args.parent.open("rb") as source:
        if hashlib.file_digest(source, "sha256").hexdigest() != PARENT_TEXT:
            raise ValueError("Unexpected canonical Q900 parent")
    with TemporaryDirectory() as directory:
        from padding_probe import certify_clean, replay

        data, early_state = capture(args.parent, Path(__file__).parent, Path(directory))
        receipt = verify(data)
        with np.load(
            Path(__file__).with_name("native_numerator_binding.npz")
        ) as binding:
            receipt["quadratic_padding_probe"] = replay(
                binding, early_state, Path(directory)
            )
        clean = certify_clean(args.parent)
        if not set(receipt["quadratic_padding_probe"]["borrowed_clean_qubits"]) <= set(
            clean
        ):
            raise ValueError(
                "The marker borrows a wire outside the guaranteed-clean set"
            )
        receipt["certified_clean_wires_at_cut"] = clean
    with args.receipt.open("x", encoding="utf-8", newline="\n") as out:
        print(json.dumps(receipt, indent=2), file=out)
