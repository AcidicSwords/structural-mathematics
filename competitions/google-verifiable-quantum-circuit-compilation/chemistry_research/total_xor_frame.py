"""Retarget the five public ANGLE cache coordinates to the full XOR contract.

Between nonlinear operations the source circuit is an invertible affine frame.
Changing one column of its cache encoding costs one broadcast Toffoli.
"""

CACHE = (17, 24, 31, 38, 45)
PAIRS = ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3))
ALL = (1 << 128) - 1
HIDDEN = sum(1 << i for i in CACHE)
ELIGIBLE = ALL ^ (HIDDEN | 15)


def support(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def frame(raw):
    lines = raw.decode().splitlines()
    header = [
        line for line in lines if line.startswith(("APPEND_TO_REGISTER ", "REGISTER "))
    ]
    header_set = set(header)
    gates = [line for line in lines if line not in header_set]
    prefix = [f"CX q{w - 1} q{w}" for w in CACHE]
    if gates[:5] != prefix or gates[-5:] != prefix[::-1]:
        raise ValueError("Unexpected cache-coordinate change")
    rows = [1 << j for j in range(128)]
    inverse_columns = rows.copy()
    offsets = [0] * 128
    events = []
    for line in gates[5:-5]:
        op, *args = line.split()
        q = [int(x[1:]) for x in args if x.startswith("q")]
        b = next((int(x[1:]) for x in args if x.startswith("b")), None)
        direction = 0
        if op in ("CX", "X", "CCX") and b is not None:
            raise ValueError("Conditional value gate is outside the frame contract")
        if op == "CX":
            left, right = q
            rows[right] ^= rows[left]
            offsets[right] ^= offsets[left]
            inverse_columns[left] ^= inverse_columns[right]
            continue
        if op == "X":
            offsets[q[0]] ^= 1
            continue
        if op == "CCX":
            direction = inverse_columns[q.pop()]
        elif op == "HMR":
            direction = inverse_columns[q[0]]
        elif op not in ("Z", "CZ"):
            raise ValueError(f"Unexpected source operation {op}")
        if direction & (HIDDEN | 15):
            raise ValueError(
                "A nonlinear update changes the protected cache or low address"
            )
        events.append((op, b, direction, [(rows[j], offsets[j]) for j in q]))
    for j in (*CACHE, 0, 1, 2, 3):
        if rows[j] != 1 << j or offsets[j]:
            raise ValueError("Final affine frame changes a protected coordinate")
    return header, prefix, events, rows, offsets


def cache_part(row):
    return sum((row >> i & 1) << j for j, i in enumerate(CACHE))


def extend_frame(equations, forms):
    updated = equations.copy()
    for row, _ in forms:
        coefficients, rhs = row & ELIGIBLE, cache_part(row)
        while coefficients:
            pivot = coefficients.bit_length() - 1
            if pivot not in updated:
                updated[pivot] = (coefficients, rhs)
                break
            other, constant = updated[pivot]
            coefficients ^= other
            rhs ^= constant
        if not coefficients and rhs:
            return None
    return updated


def minimum_changes(events, rows, fold_z_phases=False):
    """Greedily cover each cache bit's ordered equations by maximal feasible intervals.

    A subinterval of a feasible interval is feasible. Extending the first interval
    as far as possible preserves an optimal segment count, including fixed endpoints.
    """
    special = [extend_frame({}, event[3]) is None for event in events]
    grouped = [
        [(row & ELIGIBLE, cache_part(row)) for row, _ in event[3]]
        if not skip and not (fold_z_phases and event[0] == "Z")
        else []
        for event, skip in zip(events, special)
    ]
    schedule = {}
    for j, g in enumerate(CACHE):

        def add(system, equations):
            trial = system.copy()
            for x, rhs in equations:
                y = rhs >> j & 1
                while x:
                    p = x.bit_length() - 1
                    if p not in trial:
                        trial[p] = (x, y)
                        break
                    h, b = trial[p]
                    x ^= h
                    y ^= b
                if not x and y:
                    return None
            return trial

        def satisfies(equations, encoded):
            return all(
                ((x & encoded).bit_count() ^ (rhs >> j)) & 1 == 0
                for x, rhs in equations
            )

        def solve(system):
            value = 0
            for pivot, (x, y) in sorted(system.items()):
                if ((x & value).bit_count() ^ y) & 1:
                    value |= 1 << pivot
            return value

        endpoint_system = add(
            {},
            [
                (r & ELIGIBLE, cache_part(r))
                for idx, r in enumerate(rows)
                if idx not in CACHE
            ],
        )
        if endpoint_system is None:
            raise ValueError("Final cache re-encoding would change the low address")
        endpoint = solve(endpoint_system)
        current = 0
        pos = 0
        while pos < len(events):
            if satisfies(grouped[pos], current):
                pos += 1
                continue
            end = pos
            system = {}
            while end < len(events):
                extended = add(system, grouped[end])
                if extended is None:
                    break
                system = extended
                end += 1
            if end == pos:
                raise ValueError("Single-bit frame condition failed")
            nxt = (
                endpoint
                if end == len(events)
                and all(
                    ((x & endpoint).bit_count() & 1) == v for x, v in system.values()
                )
                else solve(system)
            )
            schedule.setdefault(pos, []).append((j, nxt ^ current))
            current = nxt
            pos = end
    return schedule, special


def compile_frame(raw, fold_z_phases=False, output_gauge=None, joint_quadratic=False):
    header, prefix, events, rows, offsets = frame(raw)
    lines = header + prefix
    twisting = [0] * 5
    pending = dict(output_gauge or {})
    if any(j not in range(5) or mask & ~HIDDEN for j, mask in pending.items()):
        raise ValueError("A physical gauge may write only the five preserved word bits")

    def emit(op, wires, b=None):
        suffix = "" if b is None else (" b" if op == "HMR" else " if b") + str(b)
        lines.append(
            op + (" " if wires else "") + " ".join(f"q{x}" for x in wires) + suffix
        )

    def cxs(operations):
        for a, b in operations:
            emit("CX", [a, b])

    def broadcast(direction, core):
        pivot, *others = support(direction)
        steps = [(pivot, j) for j in others]
        cxs(steps)
        core(pivot, direction ^ (1 << pivot))
        cxs(reversed(steps))

    def phase_or_write(form, bit, target):
        row, const = form
        for j in support(row):
            emit("Z", [j], bit) if target is None else emit("CX", [j, target])
        if const:
            emit("NEG", [], bit) if target is None else emit("X", [target])

    def product(left, right, bit, target):
        x, xc = left
        y, yc = right
        if not x or not y or x == y:
            form = (
                (right if xc else (0, 0))
                if not x
                else (
                    (left if yc else (0, 0))
                    if not y
                    else (left if xc == yc else (0, 0))
                )
            )
            phase_or_write(form, bit, target)
            return
        a = next(support(x))
        touched = bool(y >> a & 1)
        other = y ^ x if touched else y
        b = next(support(other))
        steps = [(j, a) for j in support(x ^ (1 << a))] + [
            (j, b) for j in support(other ^ (1 << b))
        ]
        if touched:
            steps.append((a, b))
        cxs(steps)
        if xc:
            emit("X", [a])
        if yc:
            emit("X", [b])
        emit("CZ", [a, b], bit) if target is None else emit("CCX", [a, b, target])
        if yc:
            emit("X", [b])
        if xc:
            emit("X", [a])
        cxs(reversed(steps))

    def run(event):
        op, bit, v, forms = event
        if op == "Z" and fold_z_phases:
            row, off = forms[0]
            residual = cache_part(row)
            for j, encoded in enumerate(twisting):
                residual ^= ((row & encoded).bit_count() % 2) << j
            phase_or_write((row & ~HIDDEN, off), bit, None)
            for j in support(residual):
                emit("CZ", PAIRS[j], bit)
            return
        for row, _ in forms:
            if cache_part(row) != sum(
                ((m & row).bit_count() % 2) << j for j, m in enumerate(twisting)
            ):
                raise ValueError("Unrepresented control in affine frame")
        forms = [(row & ~HIDDEN, b) for row, b in forms]
        if op == "Z":
            phase_or_write(forms[0], bit, None)
        elif op == "CZ":
            product(*forms, bit, None)
        else:

            def update(t, others):
                pulled = [
                    (r ^ (((r & others).bit_count() % 2) << t), c) for r, c in forms
                ]
                if op == "HMR":
                    row, c = pulled[0]
                    if not row & (1 << t):
                        raise ValueError("Inconsistent measurement direction")
                    steps = [(j, t) for j in support(row ^ (1 << t))]
                    cxs(steps)
                    if c:
                        emit("X", [t])
                    emit("HMR", [t], bit)
                    if c:
                        emit("X", [t])
                    cxs(reversed(steps))
                else:
                    if any(row & (1 << t) for row, _ in pulled):
                        raise ValueError("Control includes target")
                    product(*pulled, None, t)

            broadcast(v, update)

    def direct_cubic(event):
        op, bit, v, forms = event
        if (
            len(forms) != 2
            or forms[0] != (1, 0)
            or forms[1][1]
            or forms[1][0].bit_count() != 1
        ):
            raise ValueError("Unrecognized pure low-address term")
        j = CACHE.index(forms[1][0].bit_length() - 1)
        a, b = PAIRS[j]
        if 0 in (a, b):
            raise ValueError("Expected three distinct controls")
        if op == "CZ":
            emit("CCZ", [0, a, b], bit)
        elif op == "CCX":

            def update(t, _):
                # Borrow a protected target bit. The two updates cancel its unknown input.
                dirty = CACHE[0]
                for controls in [[a, b, dirty], [dirty, 0, t]] * 2:
                    emit("CCX", controls)

            broadcast(v, update)
        else:
            raise ValueError("Unexpected cubic operation")

    def cache_updates(updates):
        if joint_quadratic:
            from quadratic_broadcast import PAIRS4, lower
            directions = [0] * 6
            for j, direction in updates:
                directions[PAIRS4.index(PAIRS[j])] ^= direction
            lines.extend(lower(directions))
        else:
            for j, direction in updates:
                if direction:
                    broadcast(direction, lambda dest, _: emit("CCX", [*PAIRS[j], dest]))

    schedule, special = minimum_changes(events, rows, fold_z_phases)
    for t, event in enumerate(events):
        updates = []
        for j, mask in schedule.get(t, []):
            updates.append((j, mask ^ pending.pop(j, 0)))
            twisting[j] ^= mask
        cache_updates(updates)
        if special[t]:
            direct_cubic(event)
        else:
            run(event)
    if any(pending.values()):
        raise ValueError("A requested physical update had no matching broadcast")
    # Apply the final free-coordinate frame by reversing row reduction.
    mat = [(1 << j) if j in CACHE else r & ~HIDDEN for j, r in enumerate(rows)]
    reduction = []
    for col in range(128):
        if not mat[col] >> col & 1:
            j = next(j for j in range(col + 1, 128) if mat[j] >> col & 1)
            for x, y in ((j, col), (col, j), (j, col)):
                mat[y] ^= mat[x]
                reduction.append((x, y))
        for j in range(128):
            if j != col and mat[j] >> col & 1:
                mat[j] ^= mat[col]
                reduction.append((col, j))
    cxs(reversed(reduction))
    for j, c in enumerate(offsets):
        if c:
            emit("X", [j])
    updates = []
    for j, g in enumerate(CACHE):
        mask = sum(
            1 << i
            for i, r in enumerate(rows)
            if i not in CACHE and (((r & twisting[j]).bit_count() ^ (r >> g)) & 1)
        )
        if mask:
            updates.append((j, mask))
    cache_updates(updates)
    return "\n".join(lines + prefix[::-1]) + "\n"
