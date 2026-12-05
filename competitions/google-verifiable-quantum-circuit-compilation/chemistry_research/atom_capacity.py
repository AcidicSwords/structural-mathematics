"""Certified separation after deleting an arbitrary subset of the incumbent orbital rays."""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np
from scipy.linalg import cholesky, solve_triangular
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
from scipy.sparse.linalg import eigsh

from rank_bounds import inputs

EPS = np.finfo(float).eps


def upper(a):
    # The longest norm calculation contains fewer than 9 million elements.
    return float(np.linalg.norm(a)) * (1 + 1.0e-8) + 1.0e-270


def lower(a):
    return max(0.0, float(np.linalg.norm(a)) * (1 - 1.0e-8) - 1.0e-270)


def product_error(a, b):
    # Standard binary64 dot-product forward error, conservatively using eps
    # in place of unit roundoff; applies to each matrix entry before summation.
    n = a.shape[1]
    return (n * EPS / (1 - n * EPS)) * upper(a) * upper(b) + 1.0e-260


def diagonal_one_body_bound(model, p):
    # Every native two-body correction to the one-body matrix is a linear
    # combination of these projectors, for any copy factors and offsets.
    row, col = np.tril_indices(model.num_orbitals)
    off = row != col
    m = p[:, off]
    base = (
        model.ref["h1_thc"]
        - 0.5 * model.ref["electrons"] * model.S
        + model.beta_1 * np.eye(model.num_orbitals)
    )[row[off], col[off]] * np.sqrt(2.0)
    c = solve_triangular(cholesky(m @ m.T, lower=True), np.eye(len(m)), lower=True)
    q = c @ m
    qerr = product_error(c, m)
    ortho = (
        upper(q @ q.T - np.eye(len(m)))
        + product_error(q, q.T)
        + 2 * qerr * upper(q)
        + qerr**2
        + 1.0e-12
    )
    assert ortho < 0.001
    co = (c.T @ (q @ base)).reshape(-1, 1)
    residual = base[:, None] - m.T @ co
    approx = (
        product_error(m.T, co) + EPS * (upper(base) + upper(m) * upper(co)) + 1.0e-10
    )
    projected = (
        upper(q @ residual) + product_error(q, residual) + qerr * upper(residual)
    )
    floor = lower(residual) - approx - projected / np.sqrt(1 - ortho) - 1.0e-10
    return dict(
        off_diagonal_coordinates=int(off.sum()),
        all_ray_linear_span=len(m),
        h1_error_lower_for_diagonal_orbital_readout=float(floor),
    )


def positive_principal_minors(matrix):
    """Verify Sylvester's criterion by exact fraction-free elimination."""
    data = [list(map(int, row)) for row in matrix]
    previous = 1
    for k in range(len(data)):
        pivot = data[k][k]
        assert pivot > 0
        for i in range(k + 1, len(data)):
            for j in range(i, len(data)):
                numerator = pivot * data[i][j] - data[i][k] * data[k][j]
                value, remainder = divmod(numerator, previous)
                assert remainder == 0
                data[i][j] = data[j][i] = value
        previous = pivot


def sign_sector_bound(target, n):
    """Exclude any nontrivial original-orbital sign sector, allowing new rays."""
    row, col = np.tril_indices(n)
    pair = np.empty((n, n), int)
    pair[row, col] = pair[col, row] = np.arange(len(row))
    diag = np.diag(pair)
    costs = np.zeros((n, n))
    for a in range(n):
        for b in range(a):
            k = np.array([i for i in range(n) if i not in (a, b)])
            entries = np.r_[target[pair[a, b], diag], target[pair[a, k], pair[b, k]]]
            # Exactly two odd labels a,b. The two transposed tensor entries
            # are distinct and equal in the symmetric reference.
            costs[a, b] = costs[b, a] = 2 * np.sum(entries**2)
    assert np.array_equal(target, target.T)
    scale = 10_000_000
    # Round each edge down, with an extra integer of guard against roundoff.
    assert 1000 * EPS * float(costs.max()) * scale < 1
    capacities = np.maximum(0, np.floor(costs * scale).astype(np.int64) - 1)
    assert np.max(capacities.sum(axis=0)) < 2**31
    net = csr_matrix(capacities)
    values = []
    for t in range(1, n):
        result = maximum_flow(net, 0, t)
        flow = result.flow.toarray().astype(np.int64)
        div = flow.sum(axis=1)
        assert np.array_equal(flow, -flow.T) and np.all(flow <= capacities)
        assert div[0] == result.flow_value and div[t] == -div[0]
        assert not np.any(np.delete(div, [0, t]))
        values.append(int(div[0]))
    # On 1-perp, this matrix equals n times Laplacian - n times
    # spectral_floor I. On the constant direction its eigenvalue is n.
    spectral_floor = 83_000
    ident = np.eye(n, dtype=np.int64)
    laplacian = np.diag(capacities.sum(axis=1)) - capacities
    positive_principal_minors(n * (laplacian - spectral_floor * ident) + spectral_floor + 1)
    # For a cut with 2 <= k <= n-2 the centered indicator has
    # norm squared k(n-k)/n >= 2(n-2)/n. Every crossing edge pays.
    multiple_floor = np.sqrt((spectral_floor / scale) * 2 * (n - 2) / n) * (1 - 1e-8)
    singleton_doses = []
    for site in range(n):
        odd = (row == site) != (col == site)
        # The two transpose rectangles are disjoint and have equal norm.
        singleton_doses.append(float(np.sqrt(2) * np.linalg.norm(target[np.ix_(odd, ~odd)])))
    order = np.argsort(singleton_doses)
    optimum = singleton_doses[order[0]]
    lower_opt = optimum * (1 - 1.0e-8)
    upper_opt = optimum * (1 + 1.0e-8)
    other_singletons = singleton_doses[order[1]] * (1 - 1.0e-8)
    assert upper_opt < min(other_singletons, multiple_floor)
    return dict(
        orbitals=n,
        verified_integral_flows=len(values),
        integer_scale=scale,
        minimum_flow=min(values),
        h2_lower_for_any_nontrivial_sign_invariance=float(
            np.sqrt(min(values) / scale) * (1.0 - 1.0e-8)
        ),
        laplacian_gap_lower=spectral_floor / scale,
        positive_integer_principal_minors=n,
        multiple_sites_error_lower=float(multiple_floor),
        best_singleton_zero_based=int(order[0]),
        all_other_singletons_error_lower=other_singletons,
        optimal_invariant_tensor_error_interval=[lower_opt, upper_opt],
    )


def check(data, source, weight_file):
    model, target, p = inputs(data, source)
    count, ambient = p.shape
    assert (count, ambient) == (1143, 2926)
    # The calculation certifies the stated input arrays using ordinary IEEE
    # binary64 matrix products. All candidate matrices below may be inexact.
    gram = p @ p.T
    chol = cholesky(gram, lower=True)
    change = solve_triangular(chol, np.eye(count), lower=True)
    q = change @ p
    change_error = product_error(change, p)
    ortho = upper(q @ q.T - np.eye(count)) + product_error(q, q.T)
    ortho += 2 * change_error * upper(q) + change_error**2 + 1.0e-12
    assert ortho < 0.001
    q_norm = (1 + ortho) ** 0.5
    # change*p is an exact basis for span(p); its singular values are
    # enclosed by sqrt(1+-ortho). This also bounds sigma_min(p).
    sigma_p = (1 - ortho) ** 0.5 / upper(change)
    h = (q @ target) @ q.T
    h = (h + h.T) * 0.5
    # Define H0=(change*p)^T h (change*p) exactly. It has the required
    # row/column support regardless of how h was chosen.
    mid = q.T @ h
    h0 = mid @ q
    error_h0 = product_error(q.T, h) * upper(q) + product_error(mid, q)
    error_h0 += upper(h) * change_error * (2 * q_norm + change_error)
    residual = target - h0
    error_h0 += EPS * (upper(target) + upper(h0)) + 1.0e-12
    mid = q @ residual
    reproj = mid @ q.T
    error_reproj = product_error(q, residual) * upper(q) + product_error(mid, q.T)
    error_reproj += upper(residual) * change_error * (2 * q_norm + change_error)
    error_parallel = (upper(reproj) + error_reproj) / (1 - ortho) + error_h0
    # The true H=P_span target P_span differs from the numerical h0 by this.
    error_reference = error_parallel + error_h0
    outside = max(0.0, lower(residual) - error_reference)

    # For candidate K in any retained ray span, a dual f_i to an omitted
    # ray obeys f_i K=0. Use measured leakage bounds for the actual binary64
    # f_i; the latter need not be exactly dual or exactly in the full span.
    f = change.T @ q
    f /= np.linalg.norm(f, axis=1)[:, None]
    v = f @ h0
    v /= np.linalg.norm(v, axis=1)[:, None]
    fn = float(np.max(np.linalg.norm(f, axis=1))) * (1 + 1.0e-8)
    vn = float(np.max(np.linalg.norm(v, axis=1))) * (1 + 1.0e-8)
    fp = f @ p.T
    np.fill_diagonal(fp, 0.0)
    eps_row = (ambient * EPS / (1 - ambient * EPS)) * fn * upper(p)
    leak = (np.linalg.norm(fp, axis=1) * (1 + 1.0e-8) + eps_row) / sigma_p
    image = f @ h0
    response = (image * v).sum(1)
    target_err = (ambient * EPS / (1 - ambient * EPS)) * fn * upper(h0) * vn
    target_err += (
        (ambient * EPS / (1 - ambient * EPS)) * np.linalg.norm(image, axis=1).max() * vn
    )
    target_err += fn * vn * error_reference + 1.0e-11
    cap = 0.020
    # Outside a generous radius the published lower bounds already hold.
    # Inside it, ||K|| <= ||target||+radius.
    radius = 0.100
    # Projecting the observers to span(p) does not increase their Gram norm.
    guaranteed = np.maximum(
        0.0, abs(response) - target_err - (upper(target) + radius) * leak * vn
    )
    ff = f @ f.T
    vv = v @ v.T
    fv = f @ v.T
    inner = (ff * vv + fv * fv.T) * 0.5
    raw = (inner / response[:, None]) / response[None, :]
    with np.load(weight_file) as weights:
        programs = {k: weights[k] for k in weights.files}
    programs["clipped"] = np.minimum(1.0, (195000.0 / np.diag(raw)) ** 2)
    results = {}
    for name, w in programs.items():
        assert w.shape == (count,) and np.all(w > 0) and np.all(w <= 1)
        # The row multipliers are treated as exact binary64 numbers.
        s = np.sqrt(w) / abs(response)
        m = (s[:, None] * inner) * s[None, :]
        m = (m + m.T) * 0.5
        # Entrywise matrix-roundoff bound for the Gram of normalized
        # symmetric rank-one observers; spectral norm <= number of rows
        # times maximum entrywise error. F and V have nearly unit rows.
        gain = ambient * EPS / (1 - ambient * EPS)
        gram_error = (
            count * max(s) ** 2 * fn**2 * vn**2 * (2 * gain + gain**2 + 10 * EPS)
        )
        largest = eigsh(
            m,
            k=1,
            which="LA",
            tol=1.0e-10,
            v0=np.ones(count),
            return_eigenvectors=False,
        )[0]
        # A positive Cholesky factor of shift*I-M certifies an upper spectral
        # bound, independently of the eigensolver's termination criterion.
        shift = float(largest + 1.0)
        tri = cholesky(shift * np.eye(count) - m, lower=True)
        defect = upper(shift * np.eye(count) - m - tri @ tri.T) + product_error(
            tri, tri.T
        )
        bound = shift + defect + gram_error + 1.0e-6
        energies = np.sort((s * guaranteed) ** 2)
        sums = np.cumsum(energies) * (1 - 1.0e-8)
        floors = np.minimum(radius, np.sqrt(outside**2 + sums / bound) * (1 - 1.0e-8))
        excluded = int(np.flatnonzero(floors > cap)[0] + 1)
        results[name] = dict(
            first_excluded_deletions=excluded,
            minimum_retained_rays=count - excluded + 1,
            boundary_before=float(floors[excluded - 2]),
            boundary_after=float(floors[excluded - 1]),
            h2_lower_if_100_deleted=float(floors[99]),
            h2_lower_if_127_deleted=float(floors[126]),
            h2_lower_if_195_deleted=float(floors[194]),
            frame_upper=bound,
            gram_roundoff_upper=gram_error,
            cholesky_defect_upper=defect,
        )
    return dict(
        source_sha256=hashlib.file_digest(source.open("rb"), "sha256").hexdigest(),
        fixed_orbital_rays=count,
        pair_space_dimension=ambient,
        frobenius_acceptance_cut=cap,
        candidate_norm_radius=radius,
        ortho_error_upper=ortho,
        lowest_singular_value_lower=sigma_p,
        maximum_in_span_reference_error=error_reference,
        reference_outside_floor=outside,
        maximum_omitted_ray_leakage=float(leak.max()),
        diagonal_one_body=diagonal_one_body_bound(model, p),
        sign_sectors=sign_sector_bound(target, model.num_orbitals),
        results=results,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--data", required=True, type=Path)
    cli.add_argument("source", type=Path)
    cli.add_argument(
        "--weights",
        type=Path,
        default=Path(__file__).with_name("atom_capacity_weights.npz"),
    )
    args = cli.parse_args()
    print(json.dumps(check(args.data.resolve(), args.source, args.weights), indent=2))
