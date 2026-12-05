"""Source-bound conditional Farkas acquisition over explicit Boolean tables.

Exact certificate checking is independent of the exact rational phase-I simplex search.
None means feasible local relaxation, never satisfiability. The simplex search
is a reference implementation, not a claimed polynomial-time LP algorithm.
"""
from dataclasses import dataclass
from itertools import product
from fractions import Fraction
from math import lcm


@dataclass(frozen=True)
class Table:
    scope: tuple[int, ...]
    rows: tuple[tuple[int, ...], ...]


@dataclass(frozen=True)
class Source:
    n: int
    clauses: tuple[tuple[int, ...], ...]
    tables: tuple[Table, ...]
    A: tuple[tuple[int, ...], ...]
    b: tuple[int, ...]
    size: int


@dataclass(frozen=True)
class Certificate:
    guard: tuple[int, ...]
    y: tuple[int, ...]
    z: tuple[int, ...]


def compile_cnf(n, clauses):
    """Exact explicit clause relations, normalization and singleton overlaps.

    A clause of width k costs 2**k here; the intended input is bounded-width
    CNF. Arbitrary learned clauses should use definitional OR gates instead.
    """
    if type(n) is not int or n < 0:
        raise ValueError("invalid variable count")
    clauses = tuple(tuple(c) for c in clauses)
    if any(type(l) is not int or not 1 <= abs(l) <= n
           for c in clauses for l in c):
        raise ValueError("invalid literal")
    tables = [Table((i,), ((0,), (1,))) for i in range(1, n + 1)]
    for clause in clauses:
        scope = tuple(sorted(set(map(abs, clause))))
        pos = {x: j for j, x in enumerate(scope)}
        rows = tuple(a for a in product((0, 1), repeat=len(scope))
                     if any(a[pos[abs(l)]] == int(l > 0) for l in clause))
        tables.append(Table(scope, rows))
    offsets = [0]
    for table in tables:
        offsets.append(offsets[-1] + len(table.rows))
    N = offsets[-1]
    A, b = [], []
    for i, table in enumerate(tables):
        row = [0] * N
        row[offsets[i]:offsets[i+1]] = [1] * len(table.rows)
        A.append(tuple(row)); b.append(1)
        if i < n:
            continue
        for j, x in enumerate(table.scope):
            row = [0] * N
            row[2*(x-1)+1] = -1
            for a, vals in enumerate(table.rows):
                row[offsets[i]+a] = vals[j]
            A.append(tuple(row)); b.append(0)
    return Source(n, clauses, tuple(tables), tuple(A), tuple(b), N)


def _literal_column(source, l):
    if type(l) is not int or not 1 <= abs(l) <= source.n:
        raise ValueError("invalid guard literal")
    return 2*(abs(l)-1) + int(l > 0)


def verify(source, certificate):
    """Return exact (nonnegative row costs, negative conditional total).

    Reconstruct coefficients from the same source; never trust solver output
    or a claimed cost vector. Zero guard multipliers must be removed.
    """
    g, y, z = certificate.guard, certificate.y, certificate.z
    if len(y) != len(source.b) or len(g) != len(z) or len(set(g)) != len(g):
        raise ValueError("certificate dimensions or duplicate guard")
    if any(type(v) is not int for v in (*y, *z)) or any(v == 0 for v in z):
        raise ValueError("noninteger or unused multiplier")
    costs = [sum(y[i]*source.A[i][j] for i in range(len(y)))
             for j in range(source.size)]
    for l, v in zip(g, z):
        costs[_literal_column(source, l)] += v
    C = sum(a*b for a, b in zip(y, source.b)) + sum(z)
    if C >= 0 or any(c < 0 for c in costs):
        raise ValueError("not a conditional Farkas certificate")
    return tuple(costs), C


def _phase_one(rows, rhs, N):
    """Bland-rule rational phase I. Return dual y or a feasible zero cost.

    Append an artificial identity basis to the row-sign-normalized equations;
    minimize the sum of artificial variables. The artificial columns retain
    the exact inverse basis needed to recover the dual. No float tolerance.
    """
    K = len(rhs)
    if not K:
        return None
    sign = [1 if b >= 0 else -1 for b in rhs]
    T = [[Fraction(sign[i]*a) for a in rows[i]] +
         [Fraction(int(i == j)) for j in range(K)] +
         [Fraction(abs(rhs[i]))] for i in range(K)]
    basis = list(range(N, N+K))
    while True:
        artificial = [i for i, j in enumerate(basis) if j >= N]
        # Reduced cost c_j - c_B^T B^{-1} A_j.
        entering = next((j for j in range(N+K) if
                         int(j >= N) - sum(T[i][j] for i in artificial) < 0), None)
        if entering is None:
            objective = sum(T[i][-1] for i in artificial)
            if objective == 0:
                x = [Fraction(0)]*N
                for i, j in enumerate(basis):
                    if j < N:
                        x[j] = T[i][-1]
                if any(v < 0 for v in x) or any(
                        sum(a*v for a, v in zip(row, x)) != b
                        for row, b in zip(rows, rhs)):
                    raise ArithmeticError("phase-I primal check failed")
                return None
            if objective < 0:
                raise ArithmeticError("negative artificial objective")
            return [-sign[j]*sum(T[i][N+j] for i in artificial)
                    for j in range(K)]
        eligible = [i for i in range(K) if T[i][entering] > 0]
        if not eligible:
            raise ArithmeticError("phase I cannot be unbounded below")
        leaving = min(eligible, key=lambda i: (T[i][-1]/T[i][entering], basis[i]))
        pivot = T[leaving][entering]
        T[leaving] = [v/pivot for v in T[leaving]]
        for i in range(K):
            if i != leaving and T[i][entering]:
                factor = T[i][entering]
                T[i] = [a-factor*b for a, b in zip(T[i], T[leaving])]
        basis[leaving] = entering


def _acquire_once(source, seed=()):
    """Find a guarded contradiction; retain only its nonzero guard support.

    Every accepted dual is converted to integers and replayed by verify.
    None proves feasibility of this relaxation, not satisfiability of CNF.
    The seed may have arbitrary width.
    """
    seed = tuple(dict.fromkeys(seed))
    columns = tuple(_literal_column(source, l) for l in seed)
    rows = list(source.A)
    rhs = list(source.b)
    for col in columns:
        row = [0]*source.size; row[col] = 1
        rows.append(tuple(row)); rhs.append(1)
    rat = _phase_one(rows, rhs, source.size)
    if rat is None:
        return None
    scale = lcm(*(v.denominator for v in rat))
    values = [int(v*scale) for v in rat]
    split = len(source.b)
    used = [(l, v) for l, v in zip(seed, values[split:]) if v]
    cert = Certificate(tuple(l for l, _ in used), tuple(values[:split]),
                       tuple(v for _, v in used))
    verify(source, cert)
    return cert


def acquire(source, seed=()):
    """Shrink the exact dual support to an inclusion-minimal LP-infeasible guard.

    One deletion pass suffices: if dropping a literal permits a feasible
    profile, dropping additional literals cannot destroy that profile.
    This is minimal for the chosen relaxation, not for Boolean satisfiability.
    """
    cert = _acquire_once(source, seed)
    if cert is None:
        return None
    for l in cert.guard:
        if l not in cert.guard:
            continue
        smaller = _acquire_once(source, tuple(x for x in cert.guard if x != l))
        if smaller is not None:
            cert = smaller
    return cert


def learned_clause(source, cert):
    """The proof consumer receives a clause, not an alleged assignment."""
    verify(source, cert)
    return tuple(-l for l in cert.guard)


def compile_or_clause(clause, n):
    """Definitional 3-CNF for an arbitrary-width OR, using fresh coordinates.

    Returns (new variable count, clauses); projection is exactly the input
    clause. No truth table exponential in learned width is constructed.
    """
    clause = tuple(clause)
    if any(type(l) is not int or not 1 <= abs(l) <= n for l in clause):
        raise ValueError("invalid literal")
    if len(clause) <= 3:
        return n, (clause,)
    result = []
    p = clause[0]
    for q in clause[1:]:
        n += 1
        r = n
        result.extend(((-p, r), (-q, r), (p, q, -r)))
        p = r
    result.append((p,))
    return n, tuple(result)


def acquire_palette(n, clauses, palette):
    """Revisit source-bound seeds until none yields a new learned clause.

    A successful seed is retired: its certified subguard is now excluded.
    At most |palette| successful seeds and |palette|+1 sweeps. The returned
    certificates are bound to their successive Source objects. None for a
    seed is nonconclusive; only an empty learned clause certifies UNSAT.
    """
    source = compile_cnf(n, clauses)
    seeds = list(dict.fromkeys(tuple(dict.fromkeys(g)) for g in palette))
    for g in seeds:
        for l in g:
            _literal_column(source, l)
    receipts = []
    while True:
        root = acquire(source)
        if root is not None:
            return source, receipts + [(source, root)], True
        pending = []
        improved = False
        for g in seeds:
            cert = acquire(source, g)
            if cert is None:
                pending.append(g)
                continue
            receipts.append((source, cert))
            clause = learned_clause(source, cert)
            if not clause:
                return source, receipts, True
            n2, extension = compile_or_clause(clause, source.n)
            source = compile_cnf(n2, source.clauses + extension)
            improved = True
        if not improved:
            return source, receipts, False
        seeds = pending


def _resolvents(clauses):
    """Generate non-tautological source-clause compositions, not assignments."""
    for i, a in enumerate(clauses):
        for b in clauses[i+1:]:
            for pivot in a:
                if -pivot in b:
                    c = (a - {pivot}) | (b - {-pivot})
                    if all(-l not in c for l in c):
                        yield c


def _closed_witness(n, retained):
    """No backtracking once all non-tautological resolvents are subsumed."""
    a = {}
    for x in range(1, n+1):
        for v in (0, 1):
            a[x] = v
            if not any(all(abs(l) in a and a[abs(l)] != int(l > 0) for l in c)
                       for c in retained):
                break
        else:
            raise ArithmeticError("claimed resolution closure is not closed")
    return tuple(a[x] for x in range(1, n+1))


def replay(n, clauses, receipts):
    """Replay the chain against the actual initial source, not independent LPs.

    True certifies UNSAT. False means the chain consists of valid learned
    consequences but contains no empty-clause certificate.
    """
    source = compile_cnf(n, clauses)
    for i, (bound, cert) in enumerate(receipts):
        if source != bound:
            raise ValueError("receipt bound to a different source")
        clause = learned_clause(source, cert)
        if not clause:
            if i != len(receipts)-1:
                raise ValueError("receipt after contradiction")
            return True
        n2, extension = compile_or_clause(clause, source.n)
        source = compile_cnf(n2, source.clauses + extension)
    return False


def acquire_resolution(n, clauses, budget=None):
    """Complete unbudgeted acquisition; bounded calls may return UNKNOWN.

    Retain logical clauses over the original variables separately from their
    gate extensions. Every non-subsumed resolution candidate has an LP
    refutation when its complement guard is pinned. A learned subclause
    subsumes that candidate and may subsume many others. Only the number of
    learned clauses is budgeted; the rational simplex is not polynomial-time.
    """
    if budget is not None and (type(budget) is not int or budget < 0):
        raise ValueError("invalid budget")
    source = compile_cnf(n, clauses)
    retained = list(dict.fromkeys(frozenset(c) for c in source.clauses
                                  if all(-l not in c for l in c)))
    receipts = []
    while True:
        root = acquire(source)
        if root is not None:
            return "UNSAT", receipts + [(source, root)], None
        candidates = set(c for c in _resolvents(retained)
                         if not any(a <= c for a in retained))
        if not candidates:
            return "SAT", receipts, _closed_witness(n, retained)
        if budget is not None and len(receipts) >= budget:
            return "UNKNOWN", receipts, None
        c = min(candidates, key=lambda a: (len(a), tuple(sorted(a))))
        cert = acquire(source, tuple(-l for l in sorted(c)))
        if cert is None:
            raise ArithmeticError("resolution candidate failed conditional LP")
        clause = learned_clause(source, cert)
        receipts.append((source, cert))
        if not clause:
            return "UNSAT", receipts, None
        retained.append(frozenset(clause))
        n2, extension = compile_or_clause(clause, source.n)
        source = compile_cnf(n2, source.clauses + extension)
