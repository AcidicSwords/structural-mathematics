"""Check mixed finite-place and infinity coordinates against the editable 889-qubit DQI converter."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import random
import sys


def interleave(even, odd):
    result = [0] * max(2 * len(even), 2 * len(odd))
    result[0 : 2 * len(even) : 2] = even
    result[1 : 2 * len(odd) : 2] = odd
    return result


def audit(bundle, seed, repetitions):
    source = bundle / "runs/20261118T033800Z-dqi-block-source"
    sys.path.insert(0, str(source))
    import compact_finish as native
    from source_maps import physical

    model = native.M
    add, mul, scale, pad = native.add, native.mul, native.scale, native.pad
    modulus = list(native.factors(0, 8))
    p = model.trim(interleave(modulus, []))
    primes = [[model.sqrt(place.d), 1, 1] for place in native.places[:8]]
    rng = random.Random(seed)
    divisors = [[1]]
    for prime in primes:
        for _ in range(2):
            divisors.append(mul(divisors[-1], prime))
    if divisors[-1] != p or any(model.peval(p, x) == 0 for x in range(4096)):
        raise ArithmeticError("The source finite places must cover p and avoid physical sites")

    counters = Counter()
    for weight in range(18, 36):
        for trial in range(repetitions):
            case = physical(rng, weight)
            if case is None:
                counters["source_rejections"] += 1
                continue
            locator, numerator, _ = case
            if trial % 2 == 0:
                inverse = model.inv(locator[-1])
                locator = model.pscale(locator, inverse)
                numerator = model.pscale(numerator, inverse)
            a = [model.sqrt(x) for x in locator[1::2]]
            b = [model.sqrt(x) for x in locator[::2]]
            u = [model.sqrt(x) for x in numerator[::2]]
            v = [model.sqrt(x) for x in numerator[1::2]]
            lead = a[-1]
            qtop, border = model.div(b[-1], lead), model.div(u[-1], lead)
            core_b = add(b, scale(a, qtop))
            payloads = [pad(add(u[:-1], scale(a[:-1], border)), 17), v]
            try:
                frames, leaf = native.project(a, core_b, payloads)
            except ZeroDivisionError:
                counters["packed_chart_rejections"] += 1
                continue
            k = native.packed(frames, leaf, border, qtop)
            slots, tau = native.packed(frames, leaf, border, qtop, return_slots=True)
            xi = native.interp(0, 8, [item[0] for item in slots])
            eta = native.interp(0, 8, [item[1] for item in slots])
            d = model.trim(interleave(b, a))
            z = model.trim(interleave(xi, eta))
            trace_top = pad(model.pmod(mul(a, eta), modulus), 16)[15]
            tail = [
                border ^ model.mul(qtop, tau[0]) ^ trace_top,
                tau[0] ^ model.mul(qtop, tau[1]),
                tau[1],
            ]
            old = add(model.pmod(mul(d, z), p), mul(p, tail))
            if model.trim([model.mul(x, x) for x in old]) != model.trim(k):
                raise ArithmeticError(
                    "Reconstructed polynomial disagrees with the native packed scan"
                )
            counters["accepted_charts"] += 1
            counters["monic_charts"] += lead == 1
            counters["nonmonic_charts"] += lead != 1
            for divisor in divisors:
                rest = native.divexact(p, divisor)
                high_z, low_z = model.pdivmod(z, divisor)
                # These two pieces are the proposed finite coordinates and infinity jet.
                finite = model.pmod(mul(d, high_z), rest)
                jet = add(tail, model.pdivmod(mul(d, low_z), p)[0])
                new = add(finite, mul(rest, jet))
                difference = add(mul(divisor, new), old)
                if difference != mul(d, low_z) or len(new) > 35:
                    raise ArithmeticError("Mixed chart failed the exact polynomial identity")
                counters["polynomial_identities"] += 1
                if lead == 1:
                    length = len(divisor) + 2
                    low_reversed = pad(low_z, length - 3)[::-1]
                    low_reversed += [tau[1], tau[0], border ^ trace_top ^ model.mul(a[-2], tau[1])]
                    reverse_p = p[::-1]
                    reverse_d = d[::-1]
                    # Dividing by rev(p) is a fixed unipotent linear map in every chart.
                    product = pad(mul(reverse_d, low_reversed), length)[:length]
                    series = []
                    for i in range(length):
                        value = product[i]
                        for j in range(1, min(i + 1, len(reverse_p))):
                            value ^= model.mul(reverse_p[j], series[i - j])
                        series.append(value)
                    if series != pad(jet, length)[::-1]:
                        raise ArithmeticError("The monic in-place series formula failed")
                    counters["monic_series_identities"] += 1
                if len(divisor) > 1:
                    wrong = add(new, [1])
                    if not model.trim(model.pmod(add(mul(divisor, wrong), old), d)):
                        raise ArithmeticError("A one-word negative control passed")
                    counters["negative_controls_rejected"] += 1
    paths = ["compact_finish.py", "finish_fusion.py", "quadratic.py", "emit_finish_member.py"]
    return {
        "status": "PASS_SOURCE_POLYNOMIAL_IDENTITIES",
        "seed": seed,
        "trials_per_weight": repetitions,
        "weights": [18, 35],
        "counts": dict(counters),
        "charts_per_boundary": len(divisors),
        "divisor_degrees": [len(q) - 1 for q in divisors],
        "public_modulus_in_squared_label": modulus,
        "physical_labels_with_public_zero": 0,
        "native_sources": {
            name: hashlib.sha256((source / name).read_bytes()).hexdigest() for name in paths
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixed_input", type=Path)
    parser.add_argument("--repeat", type=int, default=4)
    parser.add_argument("--seed", type=int, default=20261202)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(audit(args.fixed_input.resolve(), args.seed, args.repeat), indent=2) + "\n"
    if args.output:
        args.output.write_text(result, encoding="utf-8")
    print(result, end="")
