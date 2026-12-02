"""Native post-deflation DQI conversion in mixed finite and infinity coordinates.

The generator uses the arithmetic from the published Apache-2.0 889Q decoder
kit. The ordinary and displaced charts share their input, phase and return ABI.
"""

from functools import cache

from quotient_chart import interleave
from unit_series import block_plan, middle_factors, xor_sum


def matrix(n, linear):
    columns = [linear([0] * j + [1] + [0] * (n - 1 - j)) for j in range(n)]
    if any(len(column) != n for column in columns):
        raise ValueError("Coordinate transform changed dimension")
    return tuple(zip(*columns))


class FieldProducts:
    """Accumulate a field tensor entry using only the existing operand registers."""

    def __init__(self, scope, native):
        self.g = scope
        self.native = native
        self.field = native.M

    def linear_form(self, b, words, coefficients, reverse=False):
        pivot = next(i for i, c in enumerate(coefficients) if c)
        word = words[pivot]
        if not reverse:
            self.g["scaleview"](b, word, coefficients[pivot])
        for i, c in enumerate(coefficients):
            if i != pivot:
                self.g["axpy"](b, words[i], word, c)
        if reverse:
            self.g["scaleview"](b, word, self.field.inv(coefficients[pivot]))
        return word

    def tensor_term(self, b, coefficients, data, targets, forms):
        left, right, outputs = forms
        j = next(i for i, c in enumerate(outputs) if c)
        dst = targets[j]
        x = self.linear_form(b, coefficients, left)
        y = self.linear_form(b, data, right)

        def distribute():
            for i, c in enumerate(outputs):
                if i != j:
                    self.g["axpy"](b, dst, targets[i], self.field.div(c, outputs[j]))

        distribute()
        self.g["scaleview"](b, dst, self.field.inv(outputs[j]))
        self.g["xor_product"](b, x, y, dst)
        self.g["scaleview"](b, dst, outputs[j])
        distribute()
        self.linear_form(b, data, right, True)
        self.linear_form(b, coefficients, left, True)


class MixedChart(FieldProducts):
    """D and Z are expressed in the square-root coefficient basis of the kit."""

    def __init__(self, scope, native, displaced):
        if not 0 <= displaced <= 6:
            raise ValueError("The short jet requires deg(Q)+2 < 16")
        super().__init__(scope, native)
        self.arithmetic = scope["O"].A
        self.transform = scope["transform"]
        self.displaced = displaced
        self.places = native.places[:8]
        self.modulus = list(native.factors(0, 8))
        self.p = self.field.trim(interleave(self.modulus, []))
        self.q = [1]
        for place in self.places[:displaced]:
            self.q = native.mul(self.q, [self.field.sqrt(place.d), 1, 1])
        self.rest = native.divexact(self.p, self.q)
        self.public_multiplier = native.divexact(
            scope["square"](self.modulus), [self.field.mul(a, a) for a in self.q]
        )
        if any(self.p[::-1][1 : 2 * displaced + 3]):
            raise ValueError("The chosen public modulus requires a longer infinity-jet division")

    def finite(self, polynomial):
        words = []
        for i, place in enumerate(self.places):
            even, odd = (place.reduce(polynomial[j::2]) for j in (0, 1))
            if i < self.displaced:
                theta = self.g["hroot"](i)
                words.extend(
                    a ^ xor_sum(self.field.mul(t, b) for t, b in zip(row, odd))
                    for a, row in zip(even, theta)
                )
            else:
                words.extend((*even, *odd))
        return words

    @cache
    def charts(self):
        def encode(z):
            t, low = self.field.pdivmod(z, self.q)
            return self.finite(t) + self.native.pad(low, len(self.q) - 1)[::-1]

        def decode(z):
            high, remainder = self.field.pdivmod(z, self.rest)
            return self.finite(remainder) + self.native.pad(high, len(self.q) + 2)[::-1]

        return matrix(32, encode), matrix(35, decode)

    def trace_top(self, builder, a, z, output):
        eta = z[1::2]
        a_chart = self.g["scan_chart"](18, 8)
        eta_chart = self.g["scan_chart"](16, 8)
        self.transform(builder, a, a_chart)
        self.transform(builder, eta, eta_chart)
        for i in range(8):
            self.g["top_trace"](builder, a[2 * i : 2 * i + 2], eta[2 * i : 2 * i + 2], output, i, 8)
        self.transform(builder, eta, eta_chart, True)
        self.transform(builder, a, a_chart, True)

    def field_cell(self, b, a, even, words, i, reverse, debt):
        g = self.g
        op = self.arithmetic
        place = self.places[i]
        linear = g["chart"](18, place.d)
        self.transform(b, a, linear)
        self.transform(b, even, linear)
        derivative, denominator = a[:2], even[:2]
        theta = g["hroot"](i)
        g["add_pair"](b, derivative, denominator, theta)
        if len(words) == 2:
            # One copy of this irreducible quadratic remains in p/Q.
            g["native_place"](b, [denominator, words], place.d)
            s, v = map(g["flat"], (denominator, words))
            if reverse:
                masks = g["multi_div"](b, s, [v])
                g["pay_division"](b, s, [v], masks)
                op.repay_product_input(b, v, debt)
            else:
                debt = op.emit_prefix(b, s, v, 2048)
            g["native_place"](b, [denominator, words], place.d)
        else:
            # The source's dual-number product and shared return norm.
            u, v = words[:2], words[2:]
            g["add_pair"](b, v, u, theta)
            native_views = [derivative, denominator, u, v]
            g["native_place"](b, native_views, place.d)
            da, s, uw, vw = map(g["flat"], native_views)
            if reverse:
                du = g["multi_div"](b, s, [uw])
                op.repay_product_input(b, uw, debt[1])
                op.product(b, da, uw, vw, 2048)
                dv = g["multi_div"](b, s, [vw])
                b.cx(dv[0].inverse_norm_mask, du[0].inverse_norm_mask)
                b.free(dv[0].inverse_norm_mask)
                dv[0].inverse_norm_mask = None
                g["pay_division"](b, s, [uw, vw], du + dv)
                op.repay_product_input(b, vw, debt[0])
            else:
                first = op.emit_prefix(b, s, vw, 2048)
                op.product(b, da, uw, vw, 2048)
                debt = first, op.emit_prefix(b, s, uw, 2048)
            g["native_place"](b, native_views, place.d)
            g["add_pair"](b, v, u, theta)
        g["add_pair"](b, derivative, denominator, theta)
        self.transform(b, even, linear, True)
        self.transform(b, a, linear, True)
        return debt

    def unit_prefix(self, b, d_rev, words, reverse):
        n = len(words)
        if n < 2:
            return
        _, a = block_plan(n, 0)
        # The forward triangular update must consume the original low words.
        first, last = (words[:a], words[a:]) if reverse else (words[a:], words[:a])
        self.unit_prefix(b, d_rev, first, reverse)
        for term in middle_factors(a, n - a):
            self.tensor_term(b, d_rev[1:n], words[:a], words[a:], term)
        self.unit_prefix(b, d_rev, last, reverse)

    def jet(self, b, d, words, reverse):
        length = 2 * self.displaced
        if length == 0:
            return
        low, border = words[-length - 3 : -3], words[-3:]
        rev = d[::-1]
        if reverse:
            self.unit_prefix(b, rev, low, True)
        for term in middle_factors(length, 3):
            self.tensor_term(b, rev[1 : length + 3], low, border, term)
        if not reverse:
            self.unit_prefix(b, rev, low, False)

    def border(self, b, words, coefficient, reverse):
        tau1, tau0, last = words[-3:]
        if reverse:
            self.g["xor_product"](b, coefficient, tau1, tau0)
        self.g["xor_product"](b, coefficient, tau0, last)
        if not reverse:
            self.g["xor_product"](b, coefficient, tau1, tau0)

    def stage(self, b, d, words, reverse=False, debts=None):
        """Update Z, tau1, tau0, H to G in 35 natural coefficient words."""
        a, even, z = d[1::2], d[::2], words[:32]
        encode, decode = self.charts()
        if reverse:
            self.transform(b, words, decode)
        else:
            self.trace_top(b, a, z, words[-1])
            self.border(b, words, even[-1], False)
            self.transform(b, z, encode)
        created = []
        cursor = 0
        for i in range(8):
            size = 2 if i < self.displaced else 4
            created.append(
                self.field_cell(
                    b,
                    a,
                    even,
                    words[cursor : cursor + size],
                    i,
                    reverse,
                    debts[i] if reverse else None,
                )
            )
            cursor += size
        self.jet(b, d, words, reverse)
        if reverse:
            self.transform(b, z, encode, True)
            self.border(b, words, even[-1], True)
            self.trace_top(b, a, z, words[-1])
        else:
            self.transform(b, words, decode, True)
        return created

    def finish_map(self, b, d, n, reverse=False, record=None):
        """Drop-in for the published map when the KEY supplies a monic locator."""
        if len(d) != 36 or len(n) != 35:
            raise ValueError("This kit ABI requires 36 locator and 35 numerator words")
        g = self.g
        a, even = d[1::2], d[::2]
        u, w, h = n[::2][:-1], n[1::2], n[-1]
        q, src = even[-1], even[:-1]
        z = [word for pair in zip(u[:-1], w[:-1]) for word in pair]
        packed = z + [w[-1], u[-1], h]
        old_chart = g["scan_chart"](16, 8)

        def core_coordinates(back):
            self.transform(b, u[:-1], old_chart, back)
            self.transform(b, w[:-1], old_chart, back)

        def subtract(coefficient, target, factors):
            for c, out in zip(factors, target):
                g["xor_product"](b, c, coefficient, out)

        g["V"].NewOuter._basis(b, d + n, 2048)
        if reverse:
            # The two physical high words are reversed in the packed view.
            b.swap(w[-1], u[-1])
            self.stage(b, d, packed, True, record["final"])
            core_coordinates(False)
            subtract(q, src, a)
            g["fwalk"](b, a, src, [u, w], 17, True, record["core"])
            subtract(q, src, a)
            subtract(h, u, a)
            answer = None
        else:
            subtract(h, u, a)
            subtract(q, src, a)
            core = g["fwalk"](b, a, src, [u, w], 17, False, None)
            subtract(q, src, a)
            core_coordinates(True)
            final = self.stage(b, d, packed)
            b.swap(w[-1], u[-1])
            answer = {"core": core, "final": final}
        g["V"].NewOuter._basis(b, d + n, 2)
        return answer


def install(displaced):
    """Call before held_stage_hook.install and pair with the monic KEY hook."""
    import compact_finish
    import fusion_hook

    def make(v):
        chart = MixedChart(fusion_hook.arithmetic_scope(v), compact_finish, displaced)
        return chart.finish_map, chart.public_multiplier

    fusion_hook.make_finish_map = make
