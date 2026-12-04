"""Exact union bound on a paired root-scan saving, under the independent uniform mask law."""

from math import comb


def certificate(n=4024, q=4096, shots=102400, gates_per_zero=11, mean_gain=41000):
    if min(n, q, shots, gates_per_zero, mean_gain) < 1 or q < 2:
        raise ValueError("The mask and saving parameters must be positive")
    necessary = (mean_gain + gates_per_zero - 1) // gates_per_zero
    residual_hits = max(0, necessary - 2)
    if residual_hits > n:
        return {"necessary_sites": necessary, "probability": 0}
    numerator = shots * q**2 * comb(n, residual_hits)
    denominator = q**residual_hits
    # Select the largest nonnegative integer b for which P <= 2**(-b) is certified.
    if numerator >= denominator:
        bits = 0
    else:
        bits = denominator.bit_length() - numerator.bit_length()
        if numerator << bits > denominator:
            bits -= 1
        assert numerator << bits <= denominator < numerator << (bits + 1)
    return {
        "residuals": n,
        "alphabet": q,
        "shots": shots,
        "gates_per_zero": gates_per_zero,
        "mean_saving_requested": mean_gain,
        "necessary_sites": necessary,
        "necessary_ordinary_residuals": residual_hits,
        "upper_bound_power_of_two": -bits,
    }


if __name__ == "__main__":
    import json

    print(json.dumps(certificate(), indent=2))
