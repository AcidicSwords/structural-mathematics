"""Check the degree-35 projective residue against physical errors in the editable 889Q word model."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import random
import sys

import numpy as np

from residue_observer import Field, remainder_coefficient


def source_boundary(v, errors):
    model = v.M
    _, samples, zero, infinity = v.data8(model.syndromes(errors))
    heads, _, carry = v.extractor_old(samples)
    low, high, _ = v.gauge_or(carry)
    a = v.pass_e(heads, model.mul(low, zero[0]), low, v.e_init(low, *zero, True), True)
    b = v.pass_e(heads, model.mul(high, infinity[0]), high, v.e_init(high, *infinity, False), False)
    numerator, locator, flags, head33, _ = v.end_block(a, b)
    v._true_P33[0] = head33
    if not v.native_return(heads, numerator, locator, flags).startswith("ret_ok"):
        raise ArithmeticError("native return")
    return v.synth(heads, numerator, locator)


def audit(bundle, repetitions=6):
    sys.path.insert(0, str(bundle / "src/dqi_v8"))
    import v8_model as v

    model = v.M
    ff = Field(12, 0x1053)
    random_values = random.Random(133777)
    masks = np.random.default_rng(133778)
    rejections = Counter()
    passed = []
    scales = sites = nonzero_derivatives = bucket_mismatches = overlaps = 0
    for weight in range(36):
        for _ in range(repetitions):
            errors, true_locator, true_numerator = v.make(random_values, weight)
            try:
                numerator, locator = source_boundary(v, errors)
            except (model.DomainFailure, ZeroDivisionError, ArithmeticError) as error:
                rejections[f"{type(error).__name__}:{str(error).split(':')[0]}"] += 1
                continue
            if len(locator) != 36 or model.pmul(numerator, true_locator) != model.pmul(true_numerator, locator):
                rejections["source rational boundary"] += 1
                continue
            scale = random_values.randrange(1, 4096)
            locator = model.pscale(locator, scale)
            numerator = model.pscale(numerator, scale)
            leading = locator[-1]
            scales += int(leading != 1)
            inverse = model.inv(leading)
            monic = np.array(model.pscale(locator, inverse), dtype=np.uint16)
            scaled_numerator = np.array(model.pscale(numerator, inverse) or [0], dtype=np.uint16)
            # Evaluation gives an arbitrary classical trace-dual mask rescaled into this rational chart.
            mask_poly = masks.integers(0, 4096, 4095, dtype=np.uint16)
            coefficient = remainder_coefficient(ff, scaled_numerator, monic, mask_poly)
            buckets = {}
            truth = 0
            derivative = v.C.deriv(locator)
            for beta, magnitude in errors.items():
                mask = model.peval(mask_poly, beta)
                residue = model.mul(model.mul(magnitude, beta), model.peval(v.U, beta))
                truth ^= model.mul(mask, residue)
                denominator = model.peval(derivative, beta)
                masked_numerator = model.mul(mask, model.peval(numerator, beta))
                assert model.div(masked_numerator, denominator) == model.mul(mask, residue)
                nonzero_derivatives += int(denominator != 0)
                sites += 1
                bucket = beta // 64
                if bucket in buckets:
                    overlaps += 1
                accumulated = buckets.setdefault(bucket, [0, 0])
                accumulated[0] ^= masked_numerator
                accumulated[1] ^= denominator
            assert coefficient == truth
            shortcut = 0
            for top, bottom in buckets.values():
                shortcut ^= model.div(top, bottom) if bottom else 0
            bucket_mismatches += int(shortcut != truth)
            passed.append(weight)
    return dict(trials=36 * repetitions, passed_source_charts=len(passed),
                source_chart_rejections=dict(rejections), successful_weights=sorted(set(passed)),
                projective_nonunit_leading_coeff_tests=scales, physical_sites=sites,
                nonzero_derivatives_at_physical_sites=nonzero_derivatives, residue_mismatches=0,
                one_lane_64_bucket_field_mismatches=bucket_mismatches, extra_items_in_occupied_buckets=overlaps)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixed_input", type=Path, help="pinned source bundle's fixed_input directory")
    parser.add_argument("--repeat", type=int, default=6)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(audit(args.fixed_input.resolve(), args.repeat), indent=2) + "\n"
    if args.output:
        args.output.write_text(result, encoding="utf-8")
    print(result, end="")
