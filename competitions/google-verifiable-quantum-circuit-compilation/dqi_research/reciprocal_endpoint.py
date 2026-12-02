"""Graft a ten-Toffoli reciprocal bit loan into the editable 889-qubit donor's native F8 and F10."""

import inspect
import textwrap


def install(v7):
    import endnode as end
    import kickmix as km
    import multi_qphase
    from projective_key import replace_region
    from reciprocal_bit import fill_native
    from tower_inverse import xor_product

    def scale_with_loan(builder, operand, multiplier, spare):
        fresh = builder.alloc_qubits(11)
        temporary = km.array([*fresh, spare])
        xor_product(builder, operand, multiplier, temporary)
        builder.swap(operand, temporary)
        mask = builder.alloc_bits(12)
        builder.hmr(temporary, mask)
        builder.free(fresh)
        return mask

    fwd = textwrap.dedent(inspect.getsource(end.SeqEnd.forward))
    fwd = replace_region(fwd, "Ui = ci22(b, u);", "v2, w2 = d2, e2", """
        inverse_u = ci22(b, u)
        loan = km.array([u[0]])
        loan_mask = b.alloc_bits(1)
        b.hmr(loan, loan_mask)
        R['md2'] = scale_with_loan(b, d2, inverse_u, u[0])
        R['me2'] = scale_with_loan(b, e2, inverse_u, u[0])
        fill_native(b, u, inverse_u)
        b.cz(loan_mask, loan)
        b.free(loan_mask)
        R['radial_inverse_u'] = hmr_word(b, inverse_u)
        Ui = u
    """)
    ret = textwrap.dedent(inspect.getsource(end.SeqEnd.reverse))
    ret = replace_region(ret, "if b.num_allocated_qubits + 24 > 889:", "c0 = one(b)", """
        u = Ui
        ws = (v2, w2)
        masks = [deferred_scale(b, w, u) for w in ws]
        joint_phase(b, u, list(zip(ws, masks)), R.pop('radial_inverse_u'))
        for m in masks:
            b.free(m)
        for w, m in zip(ws, (R.pop('md2'), R.pop('me2'))):
            b.cz(m, w)
            b.free(m)
        n2, d2, e2 = u, v2, w2
    """, after="mCk = hmr_word")
    namespace = dict(end.__dict__, scale_with_loan=scale_with_loan, fill_native=fill_native,
                     joint_phase=multi_qphase.emit)
    exec(compile(fwd, "<reciprocal bit-loan forward>", "exec"), namespace)
    exec(compile(ret, "<reciprocal bit-loan return>", "exec"), namespace)
    end.SeqEnd.forward = namespace["forward"]
    end.SeqEnd.reverse = namespace["reverse"]
