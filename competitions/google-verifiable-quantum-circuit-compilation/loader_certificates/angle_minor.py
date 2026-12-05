"""Validate loader lower bounds independently by direct subset parity and binary minors."""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np


def independent(values):
    basis = {}
    indices = []
    for index, column in enumerate(values):
        for pivot in sorted(basis, reverse=True):
            if column & (1 << pivot):
                column ^= basis[pivot]
        if column:
            basis[column.bit_length() - 1] = column
            indices.append(index)
    return indices


def coefficient(responses, subset):
    submask = subset
    answer = 0
    while True:
        answer ^= responses[submask]
        if submask == 0:
            return answer
        submask = (submask - 1) & subset


def verify(parameters, receipt):
    if (
        hashlib.sha256(parameters.read_bytes()).hexdigest()
        != receipt["parameter_sha256"]
    ):
        raise ValueError("receipt names a different parameter archive")
    with np.load(parameters, allow_pickle=False) as archive:
        words = archive["angle_words"]
    if len(words) != receipt["downset_rows"]:
        raise ValueError("incorrect number of valid addresses")
    width = receipt["batch"] * receipt["bits"]
    previous = [0] * len(words)
    total = 0
    expected_batches = (words.shape[1] + receipt["batch"] - 1) // receipt["batch"]
    if len(receipt["loaders"]) != expected_batches:
        raise ValueError("receipt loader count disagrees with the parameters")
    for k, loader in enumerate(receipt["loaders"]):
        if (
            len(loader["ranks_above_degrees_1_through_n_minus_1"])
            != (len(words) - 1).bit_length() - 1
        ):
            raise ValueError("incomplete degree range")
        start = k * receipt["batch"]
        current = [
            sum(
                int(v) << (i * receipt["bits"])
                for i, v in enumerate(row[start : start + receipt["batch"]])
            )
            for row in words
        ]
        responses = [a ^ b for a, b in zip(previous, current)]
        previous = current
        values = [coefficient(responses, s) for s in range(len(responses))]
        bound = 0
        for d, claimed in enumerate(
            loader["ranks_above_degrees_1_through_n_minus_1"], 1
        ):
            rows = [v for s, v in enumerate(values) if s.bit_count() > d]
            row_basis = [rows[i] for i in independent(rows)]
            cols = [
                sum(((v >> i) & 1) << j for j, v in enumerate(row_basis))
                for i in range(width)
            ]
            minor = [cols[i] for i in independent(cols)]
            if len(minor) != len(row_basis) or len(minor) != claimed:
                raise ValueError(f"incorrect projected rank in loader {k}, degree {d}")
            if claimed:
                bound = max(bound, d - 1 + claimed)
        if bound != loader["AND_lower_bound"]:
            raise ValueError(f"incorrect lower bound in loader {k}")
        total += bound
    if total != receipt["total_AND_lower_bound"]:
        raise ValueError("incorrect aggregate lower bound")
    print(f"{expected_batches} loaders, {total} certified ANDs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", type=Path)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    verify(args.parameters, json.loads(args.receipt.read_text()))
