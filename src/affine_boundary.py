"""Source-discovered GF(2) interfaces before guarded-clause acquisition.

Intersect equal-scope source tables, acquire every local affine consequence,
and eliminate hidden coordinates. No enumeration of global guards. Only when
all local tables are affine is the affine projection itself an exact SAT solver.
"""
from dataclasses import dataclass
from itertools import product
from guarded_boundary import compile_cnf, acquire_resolution, replay


@dataclass(frozen=True)
class AffineCertificate:
    mask: int
    rhs: int
    support: int


def source_equations(source):
    """Canonical local equations and whether they fully define the source.

    For bounded-width CNF each scope has at most eight rows. Each equation
    mask uses original coordinate indices; no newly guessed variables.
    """
    groups = {}
    for clause in source.clauses:
        scope = tuple(sorted(set(map(abs, clause))))
        groups.setdefault(scope, []).append(clause)
    equations = []
    exact = True
    for scope, clauses in sorted(groups.items()):
        pos = {x: j for j, x in enumerate(scope)}
        universe = tuple(product((0, 1), repeat=len(scope)))
        rows = tuple(a for a in universe if all(
            any(a[pos[abs(l)]] == int(l > 0) for l in c) for c in clauses))
        if not rows:
            equations.append((0, 1))
            continue
        local = []
        for k in range(1, 1 << len(scope)):
            values = {sum(a[j] for j in range(len(scope)) if k >> j & 1) % 2
                      for a in rows}
            if len(values) == 1:
                rhs = next(iter(values))
                mask = sum(1 << (x-1) for j, x in enumerate(scope) if k >> j & 1)
                equations.append((mask, rhs))
                local.append((k, rhs))
        hull = sum(all(sum(a[j] for j in range(len(scope)) if k >> j & 1) % 2 == rhs
                       for k, rhs in local) for a in universe)
        exact = exact and hull == len(rows)
    return tuple(equations), exact


def verify_affine(source, cert):
    """Check actual source equation provenance, not just a claimed pivot."""
    equations, _ = source_equations(source)
    if (type(cert.support) is not int or cert.support < 0 or
            cert.support.bit_length() > len(equations) or
            type(cert.mask) is not int or type(cert.rhs) is not int):
        raise ValueError("invalid affine receipt")
    mask = rhs = 0
    for i, (m, b) in enumerate(equations):
        if cert.support >> i & 1:
            mask ^= m; rhs ^= b
    if (mask, rhs) != (cert.mask, cert.rhs):
        raise ValueError("incorrect source equation combination")
    return True


def _eliminate(source, order):
    equations, exact = source_equations(source)
    basis = {}
    for i, (mask, rhs) in enumerate(equations):
        support = 1 << i
        for x in order:
            if not mask >> (x-1) & 1:
                continue
            if x not in basis:
                basis[x] = AffineCertificate(mask, rhs, support)
                break
            old = basis[x]
            mask ^= old.mask; rhs ^= old.rhs; support ^= old.support
        else:
            if rhs:
                cert = AffineCertificate(0, 1, support)
                verify_affine(source, cert)
                return cert, basis, exact
    return None, basis, exact


def project_affine(source, keep):
    """Eliminate hidden coordinates before kept ones.

    Returns (contradiction, retained equations, exact). In a non-affine source
    these are all consequences of the local affine relaxation, not necessarily
    all affine consequences of the Boolean source.
    """
    keep = set(keep)
    if any(type(x) is not int or not 1 <= x <= source.n for x in keep):
        raise ValueError("invalid retained coordinate")
    order = [x for x in range(1, source.n+1) if x not in keep] + sorted(keep)
    conflict, basis, exact = _eliminate(source, order)
    if conflict is not None:
        return conflict, (), True
    projected = tuple(basis[x] for x in sorted(keep) if x in basis)
    for cert in projected:
        verify_affine(source, cert)
    return None, projected, exact


def solve_affine(source):
    """Sound refutation for any source; complete witness on affine sources."""
    order = list(range(1, source.n+1))
    conflict, basis, exact = _eliminate(source, order)
    if conflict is not None:
        return "UNSAT", conflict, None
    if not exact:
        return "UNKNOWN", None, None
    bits = 0
    for x in reversed(order):
        if x in basis:
            cert = basis[x]
            value = cert.rhs ^ ((cert.mask & bits).bit_count() % 2)
            bits |= value << (x-1)
    return "SAT", None, tuple(bits >> (x-1) & 1 for x in order)


def _encode_equation(n, mask, rhs):
    """A new affine equation has a bounded-width definitional encoding."""
    xs = [x for x in range(1, n+1) if mask >> (x-1) & 1]
    def local(scope, b):
        return tuple(tuple(-x if v else x for x, v in zip(scope, a))
                     for a in product((0, 1), repeat=len(scope)) if sum(a) % 2 != b)
    if len(xs) <= 3:
        return n, local(xs, rhs)
    clauses = []
    p = xs[0]
    for q in xs[1:]:
        n += 1
        clauses.extend(local((p, q, n), 0))
        p = n
    clauses.extend(local((p,), rhs))
    return n, tuple(clauses)


def enrich(source):
    """Transfer new reduced affine equations into the guarded LP source.

    Reconstruct and check each derived equation before adding its definitional
    encoding. An UNSAT affine source belongs in solve_affine, not here.
    """
    order = list(range(1, source.n+1))
    conflict, basis, _ = _eliminate(source, order)
    if conflict is not None:
        raise ValueError("affine contradiction must be returned directly")
    for x in reversed(order):
        if x not in basis:
            continue
        pivot = basis[x]
        for y in sorted(basis):
            old = basis[y]
            if y < x and old.mask >> (x-1) & 1:
                basis[y] = AffineCertificate(old.mask ^ pivot.mask,
                                             old.rhs ^ pivot.rhs,
                                             old.support ^ pivot.support)
    known = set(source_equations(source)[0])
    n = source.n
    clauses = list(source.clauses)
    for x in sorted(basis):
        cert = basis[x]
        if (cert.mask, cert.rhs) in known:
            continue
        verify_affine(source, cert)
        n, extension = _encode_equation(n, cert.mask, cert.rhs)
        clauses.extend(extension)
    return compile_cnf(n, clauses)


def enrich_nonlinear(source):
    """Transfer source-derived affine cancellations of nonlinear equations.

    The verifier reconstructs the same polynomial basis from original CNF.
    Each retained row is an actual consequence, not a guessed relation.
    """
    from nonlinear_boundary import acquired_affine
    known = set(source_equations(source)[0])
    n = source.n
    clauses = list(source.clauses)
    for mask, rhs in acquired_affine(source.n, source.clauses):
        if (mask, rhs) in known:
            continue
        n, extension = _encode_equation(n, mask, rhs)
        clauses.extend(extension)
    return compile_cnf(n, clauses)


def decide(n, clauses, budget=None, nonlinear_steps=None):
    """Unified affine, optional nonlinear, and guarded acquisition.

    nonlinear_steps=None retains the previous affine/guarded route.
    nonlinear_steps=0 acquires root polynomial cancellations and transfers
    their affine intersection; larger values also try exact projection.
    Both budgets count steps, not bit operations; UNKNOWN is nonconclusive.
    Result = (status, proof kind, receipt, witness).
    """
    source = compile_cnf(n, clauses)
    status, receipt, witness = solve_affine(source)
    if status != "UNKNOWN":
        return status, "affine", receipt, witness
    kind = "guarded"
    if nonlinear_steps is not None:
        from nonlinear_boundary import decide as nonlinear_decide
        cert = nonlinear_decide(n, source.clauses, max_steps=nonlinear_steps)
        if cert.result != "UNKNOWN":
            witness = None if cert.witness is None else tuple(
                (cert.witness >> i) & 1 for i in range(n))
            return cert.result, "nonlinear", cert, witness
        source = enrich_nonlinear(source)
        status, receipt, witness = solve_affine(source)
        if status != "UNKNOWN":
            return status, "nonlinear-affine", receipt, None if witness is None else witness[:n]
        kind = "nonlinear-guarded"
    enriched = enrich(source)
    status, receipt, witness = acquire_resolution(enriched.n, enriched.clauses, budget)
    return status, kind, receipt, None if witness is None else witness[:n]


def verify_decision(n, clauses, result):
    source = compile_cnf(n, clauses)
    status, kind, receipt, witness = result
    if status == "SAT":
        return (witness is not None and len(witness) == n and
                all(type(v) is int and v in (0, 1) for v in witness) and
                all(any(witness[abs(l)-1] == int(l > 0) for l in c)
                    for c in source.clauses))
    if status != "UNSAT" or witness is not None:
        return False
    if kind == "nonlinear":
        from nonlinear_boundary import replay as nonlinear_replay
        return receipt.result == "UNSAT" and nonlinear_replay(n, source.clauses, receipt)
    if kind in ("nonlinear-affine", "nonlinear-guarded"):
        source = enrich_nonlinear(source)
    if kind in ("affine", "nonlinear-affine"):
        return (receipt.mask == 0 and receipt.rhs == 1 and
                verify_affine(source, receipt))
    if kind in ("guarded", "nonlinear-guarded"):
        enriched = enrich(source)
        return replay(enriched.n, enriched.clauses, receipt)
    return False
