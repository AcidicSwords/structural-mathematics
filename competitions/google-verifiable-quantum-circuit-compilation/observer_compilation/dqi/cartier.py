"""Exact Cartier observers for the native GF(4096), degree-35 DQI chart.

The value maps below are classical references.  ``phase_circuit`` emits an
ancilla-free phase circuit for a *specified coefficient
functional* of two Cartier steps.  This is not a complete arbitrary-mask DQI
replacement.  See README.md for the source boundary and remaining contract.
"""
from __future__ import annotations

from functools import cache
from pathlib import Path
import re
import sys

COMPETITION = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(COMPETITION / "leaderboard_run"))
from unit_series import FIELD as F, BITS, field_tensor, lagrange

DEGREE = 35
D_START = 0
N_START = BITS * DEGREE
TEMP_START = 2 * BITS * DEGREE
AFFINE_ONE = 1 << TEMP_START


def trim(a):
    a = list(a)
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a or [0]


def add(a, b):
    c = list(a) + [0] * max(0, len(b) - len(a))
    for i, x in enumerate(b):
        c[i] ^= x
    return trim(c)


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] ^= F.mul(x, y)
    return trim(c)


def scale(a, c):
    return trim([F.mul(x, c) for x in a])


def square(a):
    c = [0] * (2 * len(a) - 1)
    c[::2] = [F.mul(x, x) for x in a]
    return trim(c)


def divmod_poly(a, b):
    a, b = trim(a), trim(b)
    if b == [0]:
        raise ZeroDivisionError("zero polynomial")
    q = [0] * max(1, len(a) - len(b) + 1)
    inv_leading = F.inv(b[-1])
    while a != [0] and len(a) >= len(b):
        i = len(a) - len(b)
        z = F.mul(a[-1], inv_leading)
        q[i] = z
        for j, y in enumerate(b):
            a[i+j] ^= F.mul(z, y)
        a = trim(a)
    return trim(q), a


def mod(a, d):
    return divmod_poly(a, d)[1]


def derivative(a):
    return trim([a[i] if i & 1 else 0 for i in range(1, len(a))])


def gcd(a, b):
    while b != [0]:
        a, b = b, mod(a, b)
    return scale(a, F.inv(a[-1]))


def evaluate(a, x):
    y = 0
    for v in reversed(a):
        y = F.mul(y, x) ^ v
    return y


def root_product(roots):
    a = [1]
    for x in roots:
        a = mul(a, [x, 1])
    return a


def root_split(a):
    """Unique a=a0(X)^2+X*a1(X)^2, including coefficient square roots."""
    return (trim([F.power(x, 2048) for x in a[::2]]),
            trim([F.power(x, 2048) for x in a[1::2]]))


def cartier(n, d, branch=0):
    """Numerator of C(X**branch * n/d dX), branch in {0,1}."""
    if branch not in (0, 1):
        raise ValueError("Cartier decimation branch must be zero or one")
    n0, n1 = root_split(n)
    d0, d1 = root_split(d)
    if branch == 0:
        return add(mul(n0, d1), mul(n1, d0))
    return add(mul(n0, d0), [0] + mul(n1, d1))


def iterate(n, d, count):
    for _ in range(count):
        n = cartier(n, d)
    return n


def laurent_moments(n, d, count):
    """Independent long division at infinity: n/d=sum s_k X**(-k-1)."""
    if d[-1] != 1 or len(n) >= len(d):
        raise ValueError("A monic proper rational function is required")
    degree = len(d) - 1
    a = (list(n) + [0] * (degree-len(n)))[::-1]
    b = d[::-1]
    s = []
    for i in range(count):
        x = a[i] if i < len(a) else 0
        for j in range(1, min(i, degree)+1):
            x ^= F.mul(b[j], s[i-j])
        s.append(x)
    return s


def moment_by_bits(n, d, index):
    """Return one Laurent moment through fixed-denominator decimation."""
    degree = len(d) - 1
    power = 1
    while index:
        n = cartier(n, d, index & 1)
        index >>= 1
        power *= 2
    top = n[degree-1] if len(n) == degree else 0
    return F.power(top, power)


def residue_pair(n, m, d):
    a = mod(mul(n, m), d)
    degree = len(d) - 1
    return F.trace(a[degree-1] if len(a) == degree else 0)


def coefficient_phase(n, weights):
    y = 0
    for x, w in zip(n, weights):
        y ^= F.mul(x, w)
    return F.trace(y)


def adjoint_linear_forms(weights, branch=0):
    """K_i(D) with Tr(sum weights*C_branch(Y))=Tr(sum Y_i*K_i(D)).

    Each row has 35 quantum D coefficients followed by its scalar constant.
    Coefficients are in the organizer polynomial basis.  This is the ordinary
    coefficient pairing, distinct from residue_pair's D-dependent pairing.
    """
    if branch not in (0, 1):
        raise ValueError("The outer Cartier branch must be zero or one")
    if len(weights) != DEGREE:
        raise ValueError("The native chart uses 35 output coefficient weights")
    rows = [[0] * (DEGREE+1) for _ in range(DEGREE)]
    for i in range(DEGREE):
        for j in range(DEGREE+1):
            if (i+j+branch) & 1:
                k = (i+j+branch-1)//2
                if k < DEGREE:
                    rows[i][j] ^= F.mul(weights[k], weights[k])
    return rows


def field_linear_mask(coefficients, bit_function, start):
    """Pull a field-valued linear form back to a binary wire covector."""
    mask = 0
    for i, c in enumerate(coefficients):
        for b in range(BITS):
            if bit_function(F.mul(c, 1 << b)):
                mask |= 1 << (start + BITS*i+b)
    return mask


def bits(mask):
    while mask:
        p = mask & -mask
        yield p.bit_length()-1
        mask ^= p


def certify_phase_block(lines, expected_forms):
    """Exact all-input check by affine propagation and a rank-at-most-four truth table.

    This does not sample quantum inputs. Every form that reaches a phase
    gate must lie in the span of the specified forms and the affine constant.
    All compatible assignments to that entire small span are then checked.
    """
    basis = {}
    for form in (*expected_forms, AFFINE_ONE):
        x = form
        for pivot in sorted(basis, reverse=True):
            if x >> pivot & 1:
                x ^= basis[pivot][0]
        if x:
            basis[x.bit_length()-1] = (x, 1 << len(basis))

    def coordinates(x):
        label = 0
        for pivot in sorted(basis, reverse=True):
            if x >> pivot & 1:
                row, tag = basis[pivot]
                x ^= row
                label ^= tag
        if x:
            raise AssertionError("Emitted phase depends on a form outside its certificate")
        return label

    state = {}
    actual = []
    for line in lines:
        pieces = line.split()
        op = pieces[0]
        if "if" in pieces:
            raise ValueError("This certificate covers unconditional phase blocks")
        wires = [int(w[1:]) for w in pieces[1:]]
        if any(wire < 0 or wire >= TEMP_START for wire in wires):
            raise ValueError("Phase certificates permit physical wires q0 through q839 only")
        for wire in wires:
            state.setdefault(wire, 1 << wire)
        if op == "CX":
            state[wires[1]] ^= state[wires[0]]
        elif op == "X":
            state[wires[0]] ^= AFFINE_ONE
        elif op == "SWAP":
            a, b = wires
            state[a], state[b] = state[b], state[a]
        elif op in ("Z", "CZ", "CCZ"):
            actual.append([coordinates(state[w]) for w in wires])
        else:
            raise ValueError(f"Unsupported gate in the exact phase certificate: {op}")
    if any(value != 1 << wire for wire, value in state.items()):
        raise AssertionError("Emitted phase block does not restore all input values")
    expected = [coordinates(form) for form in expected_forms]
    one = coordinates(AFFINE_ONE)
    for assignment in range(1 << len(basis)):
        if (assignment & one).bit_count() % 2 != 1:
            continue
        want = int(all((assignment & form).bit_count() % 2 for form in expected))
        got = 0
        for term in actual:
            got ^= int(all((assignment & form).bit_count() % 2 for form in term))
        if got != want:
            raise AssertionError("Emitted phase is not its certified Boolean product")


def parity_phase(lines, a, b=0, guard=None):
    """Apply Z(linear a) or CZ(linear a, linear b); supports are disjoint."""
    if not a:
        return
    aa = list(bits(a))
    bb = list(bits(b)) if b else []
    if set(aa) & set(bb):
        raise ValueError("Phase covectors must have disjoint registers")
    begin = len(lines)
    pre = [f"CX q{x} q{aa[0]}" for x in aa[1:]]
    if bb:
        pre += [f"CX q{x} q{bb[0]}" for x in bb[1:]]
    lines.extend(pre)
    gate = f"CZ q{aa[0]} q{bb[0]}" if bb else f"Z q{aa[0]}"
    if guard is not None:
        gate += f" if b{guard}"
    lines.append(gate)
    lines.extend(reversed(pre))
    if guard is None:
        certify_phase_block(lines[begin:], [a, b] if bb else [a])


def cubic_phase(lines, a, b, c, constant=0):
    """Phase a(N)*b(D)*(c(D)+constant), with no borrowed or clean wires.

    The two D covectors may overlap.  Gaussian elimination on their span
    materializes two independent parities on distinct original D wires.
    Dependent forms reduce exactly to a quadratic phase or zero.
    """
    if not a or not b:
        return
    if not c:
        if constant:
            parity_phase(lines, a, b)
        return
    if c == b:
        if not constant:
            parity_phase(lines, a, b)
        return
    if a & (b | c):
        raise ValueError("The N covector must be disjoint from both D forms")
    begin = len(lines)
    aa, bb = list(bits(a)), list(bits(b))
    pre = [f"CX q{x} q{aa[0]}" for x in aa[1:]]
    pre += [f"CX q{x} q{bb[0]}" for x in bb[1:]]
    changed_c = c ^ (b ^ (1 << bb[0])) if c >> bb[0] & 1 else c
    pivot = next(bits(changed_c & ~(1 << bb[0])))
    pre += [f"CX q{x} q{pivot}" for x in bits(changed_c & ~(1 << pivot))]
    lines.extend(pre)
    if constant:
        lines.append(f"X q{pivot}")
    lines.append(f"CCZ q{aa[0]} q{bb[0]} q{pivot}")
    if constant:
        lines.append(f"X q{pivot}")
    lines.extend(reversed(pre))
    certify_phase_block(lines[begin:], [a, b, c ^ (AFFINE_ONE if constant else 0)])


def squared_receiver_rows(coefficients):
    """Binary rows for the functional Tr(t*(sum c_j D_j+c_35)^2)."""
    rows, constants = [], []
    for bit in range(BITS):
        value = 1 << bit
        const = F.trace(F.mul(value, F.mul(coefficients[-1], coefficients[-1])))
        covector = 0
        for j, c in enumerate(coefficients[:-1]):
            for b in range(BITS):
                z = F.mul(c, 1 << b)
                if F.trace(F.mul(value, F.mul(z, z))):
                    covector |= 1 << (D_START + BITS*j+b)
        rows.append(covector)
        constants.append(const)
    return rows, constants


def squared_form_phase(lines, word_start, coefficients, *, input_sqrt=False):
    """Tr(word * (sum c_j D_j+c_35)^2), without a second field register."""
    for bit in range(BITS):
        value = 1 << bit
        if input_sqrt:
            value = F.power(value, 2048)
        const = F.trace(F.mul(value, F.mul(coefficients[-1], coefficients[-1])))
        covector = 0
        for j, c in enumerate(coefficients[:-1]):
            for b in range(BITS):
                z = F.mul(c, 1 << b)
                if F.trace(F.mul(value, F.mul(z, z))):
                    covector |= 1 << (D_START + BITS*j+b)
        if covector:
            parity_phase(lines, 1 << (word_start+bit), covector)
        if const:
            parity_phase(lines, 1 << (word_start+bit))


def product_terms(a, b):
    """Rank-42 tensor factors for two disjoint ordinary field-linear forms."""
    for row, weight in field_tensor():
        aa = field_linear_mask(a, lambda x: (x & row).bit_count() & 1, N_START)
        bb = field_linear_mask(b, lambda x: (x & row).bit_count() & 1, D_START)
        if aa and bb:
            yield aa, bb, weight


@cache
def interpolation_cards():
    nodes = tuple(range(34))
    cards = tuple(tuple(lagrange(nodes, j)) for j in range(34))
    # This is a complete basis check, not interpolation on random values.
    for j, card in enumerate(cards):
        if any(evaluate(card, node) != int(j == k) for k, node in enumerate(nodes)):
            raise ArithmeticError("Invalid exact degree-33 interpolation frame")
    infinity = [0]*34 + [1]
    for node, card in zip(nodes, cards, strict=True):
        for i, c in enumerate(card):
            infinity[i] ^= F.mul(F.power(node, 34), c)
    for degree in range(35):
        reconstructed = infinity.copy() if degree == 34 else [0]*35
        for node, card in zip(nodes, cards, strict=True):
            for i, c in enumerate(card):
                reconstructed[i] ^= F.mul(F.power(node, degree), c)
        if reconstructed != [int(i == degree) for i in range(35)]:
            raise ArithmeticError("Invalid degree-34 finite-plus-infinity interpolation")
    return nodes, cards


def phase_circuit(weights, branch=0, first_branch=0):
    """Emit phase Tr(weights dot C_branch(C_first_branch(N))), without helpers.

    It accepts arbitrary 35-word N and monic degree-35 D, including repeated
    roots, and restores all 840 input bits.  A fixed classical coefficient
    mask is supplied at compilation.
    No division or inverse permutation is used. The emitter specializes the
    supplied classical weights; no runtime-variable mask circuit is included.
    """
    if first_branch not in (0, 1):
        raise ValueError("The first Cartier branch must be zero or one")
    rows = adjoint_linear_forms(weights, branch)
    lines = []
    # C_0(N)=X^17*N_0+H, deg H<=33.
    # C_1(N)=X^18*N_1+H, deg H<=34; the leading H coefficient is sqrt(N34*D34).
    for j in range(18-first_branch):
        squared_form_phase(lines, N_START + BITS*(2*j+first_branch), rows[j+17+first_branch])
    nodes, cards = interpolation_cards()
    product_count = 0
    infinity_receiver = list(rows[34])

    def emit_contraction(terms, receiver):
        receiver_rows, constants = squared_receiver_rows(receiver)
        for aa, bb, weight in terms:
            cc = const = 0
            for bit in bits(weight):
                cc ^= receiver_rows[bit]
                const ^= constants[bit]
            cubic_phase(lines, aa, bb, cc, const)

    for node, card in zip(nodes, cards, strict=True):
        # H(node)^2=A*B+C*E.  Squaring the receiver is a free dual change.
        node2 = F.mul(node, node)
        a = [F.power(node2, i//2) if i % 2 == 0 else 0 for i in range(35)]
        b = [F.power(node2, i//2) if i % 2 == 1-first_branch else 0 for i in range(35)]
        c = [F.power(node2, i//2+first_branch) if i % 2 == 1 else 0 for i in range(35)]
        e = [F.power(node2, i//2) if i % 2 == first_branch else 0 for i in range(35)]
        terms = list(product_terms(a, b)) + list(product_terms(c, e))
        product_count += 1 + int(any(c))
        receiver = [0] * 36
        for i, coefficient in enumerate(card):
            for j, x in enumerate(rows[i]):
                receiver[j] ^= F.mul(coefficient, x)
        if first_branch:
            for j, x in enumerate(receiver):
                infinity_receiver[j] ^= F.mul(F.power(node, 34), x)
        emit_contraction(terms, receiver)
    if first_branch:
        leading = [0]*34 + [1]
        emit_contraction(list(product_terms(leading, leading)), infinity_receiver)
        product_count += 1
    counts = {}
    for line in lines:
        op = line.split()[0]
        counts[op] = counts.get(op, 0) + 1
    return lines, dict(input_qubits=840, clean_helper_qubits=0, total_qubits=840,
                       GF4096_products=product_count, instructions=len(lines),
                       operation_counts=counts, coefficient_mask=list(weights),
                       first_cartier_branch=first_branch, outer_cartier_branch=branch,
                       dynamic_mask_emitted=False,
                       exact_affine_phase_block_certificate=True)


def native_affine_wrapper(lines, binding):
    """Conjugate the logical phase by the retained 900-wire affine D,N chart.

    Every chart bank is checked to have full binary rank 420.  The other 60
    physical wires, including q438, are not accessed.  No sampled zero-wire
    assumption is made by this wrapper.
    """
    coefficients = binding["wire_coefficients"]
    offset = binding["offset"]
    physical = []
    prepare = []
    linear_counts = []
    for bank in (0, 35):
        active = [i for i, row in enumerate(coefficients[:, bank:bank+35]) if row.any()]
        if len(active) != 420:
            raise ValueError("The native bank does not have 420 physical wires")
        matrix = [sum(((int(coefficients[q, bank+k//12]) >> (k % 12)) & 1) << j
                      for j, q in enumerate(active)) for k in range(420)]
        work = matrix.copy()
        elimination = []
        for k in range(420):
            pivot = next((i for i in range(k, 420) if work[i] >> k & 1), None)
            if pivot is None:
                raise ValueError("The native affine bank map is singular")
            if pivot != k:
                work[k], work[pivot] = work[pivot], work[k]
                elimination.append(("SWAP", k, pivot))
            for i in range(420):
                if i != k and work[i] >> k & 1:
                    work[i] ^= work[k]
                    elimination.append(("CX", k, i))
        if work != [1 << k for k in range(420)]:
            raise AssertionError("Affine bank elimination did not reach identity")
        # Independently propagate the emitted inverse elimination on basis rows.
        replay = [1 << k for k in range(420)]
        forward = list(reversed(elimination))
        for op, a, b in forward:
            if op == "SWAP":
                replay[a], replay[b] = replay[b], replay[a]
            else:
                replay[b] ^= replay[a]
            prepare.append(f"{op} q{active[a]} q{active[b]}")
        if replay != matrix:
            raise AssertionError("Emitted native affine basis transform is wrong")
        for k in range(420):
            if int(offset[bank+k//12]) >> (k % 12) & 1:
                prepare.append(f"X q{active[k]}")
        physical += active
        linear_counts.append(len(forward))
    if len(set(physical)) != 840:
        raise ValueError("The native D,N bank supports overlap")
    mapped = [re.sub(r"q(\d+)", lambda m: f"q{physical[int(m[1])]}", line) for line in lines]
    return prepare + mapped + list(reversed(prepare)), dict(
        physical_qubits=900, bank_binary_ranks=[420, 420],
        source_bank_wires=physical, unchanged_other_wires=sorted(set(range(900))-set(physical)),
        affine_prepare_gate_counts=linear_counts, affine_prepare_total=len(prepare),
        additional_CCX_CCZ=0, additional_helper_qubits=0)

