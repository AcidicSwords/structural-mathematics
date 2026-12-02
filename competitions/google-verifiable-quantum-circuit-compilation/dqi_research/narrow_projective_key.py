"""Use the zero native q1 value on s=1 to apply the monic F10 scale with a single borrowed word."""

def install(v7, tight=False):
    import endnode as end
    import kickmix as km
    import multi_qphase
    from compact_quotient import divide_one, phase_trace_six_nine_helpers
    from projective_key import install_direct, replace_one

    namespace, fwd, ret = install_direct(v7)

    def adjust_borrowed(builder, tail, heads, unit, s, cm, p, borrow, record, reverse):
        def selected(odd, action):
            if not odd:
                builder.x(cm)
            flag = builder.alloc_qubits(1)[0]
            builder.init_and(s, cm, flag)
            action(flag)
            builder.del_and(s, cm, flag)
            builder.free(km.array([flag]))
            if not odd:
                builder.x(cm)

        def add_split_escrow():
            left = builder.alloc_qubits(1)[0]
            tail.zero_xor(builder, heads[18][:22], left)
            right = builder.alloc_qubits(1)[0]
            tail.zero_xor(builder, heads[18][22:], right)
            both = builder.alloc_qubits(1)[0]
            builder.init_and(left, right, both)

            def apply_if_odd(odd):
                active = builder.alloc_qubits(1)[0]
                builder.init_and(both, odd, active)
                builder.ccx(active, heads[17][12:], unit)
                builder.del_and(both, odd, active)
                builder.free(km.array([active]))

            selected(True, apply_if_odd)
            builder.del_and(left, right, both)
            builder.free(km.array([both]))
            tail.erase_zero_flag(builder, heads[18][22:], right)
            builder.free(km.array([right]))
            tail.erase_zero_flag(builder, heads[18][:22], left)
            builder.free(km.array([left]))

        def add_escrow():
            if tight:
                add_split_escrow()
                return
            def add_if_selected(odd):
                zero = builder.alloc_qubits(1)[0]
                tail.zero_xor(builder, heads[18], zero)
                active = builder.alloc_qubits(1)[0]
                builder.init_and(zero, odd, active)
                builder.ccx(active, heads[17][12:], unit)
                builder.del_and(zero, odd, active)
                builder.free(km.array([active]))
                tail.erase_zero_flag(builder, heads[18], zero)
                builder.free(km.array([zero]))

            selected(True, add_if_selected)

        def switch_unit():
            def regular(flag):
                builder.cx(flag, borrow[0])
                builder.ccx(flag, p, borrow)

            def odd(flag):
                builder.cx(flag, borrow[0])
                builder.cx(flag, borrow[11])

            selected(False, regular)
            selected(True, odd)

        if not reverse:
            add_escrow()
        builder.x(borrow[0])
        zero = builder.alloc_qubits(1)[0]
        tail.zero_xor(builder, borrow, zero)
        builder.cx(zero, borrow[0])
        if reverse:
            switch_unit()
            mask = end.deferred_scale(builder, unit, borrow)
            if tight:
                import quotient_phase62
                original = quotient_phase62.phase_trace_quotient_six
                try:
                    quotient_phase62.phase_trace_quotient_six = phase_trace_six_nine_helpers
                    multi_qphase.emit(builder, borrow, [(unit, mask)])
                finally:
                    quotient_phase62.phase_trace_quotient_six = original
            else:
                multi_qphase.emit(builder, borrow, [(unit, mask)])
            builder.free(mask)
            switch_unit()
            divide_one(builder, unit, borrow)
            mask = record.pop("radial_borrow_mask")
            builder.cz(mask, unit)
            builder.free(mask)
        else:
            record["radial_borrow_mask"] = end.deferred_scale(builder, unit, borrow)
            switch_unit()
            divide_one(builder, unit, borrow)
            switch_unit()
        builder.cx(zero, borrow[0])
        tail.erase_zero_flag(builder, borrow, zero)
        builder.free(km.array([zero]))
        builder.x(borrow[0])
        if reverse:
            add_escrow()

    fwd = replace_one(fwd, "adjust(b, self.Tail, heads, Ui, s, h, q0, False)\n    ", "")
    fwd = replace_one(fwd, "h = one(b); b.ccx(s, Cm, h); C = one(b);",
                      "adjust_borrowed(b, self.Tail, heads, Ui, s, Cm, q0, q1, R, False)\n    "
                      "h = one(b); b.ccx(s, Cm, h); C = one(b);")
    ret = replace_one(ret, "\n    adjust_return(b, self.Tail, heads, sg, s, Cm, q0)", "")
    ret = replace_one(ret, "b.ccx(s, Cm, C); b.cx(Cm, C); free1(C)\n    b.cswap(s, p1, q0)",
                      "b.ccx(s, Cm, C); b.cx(Cm, C); free1(C)\n    "
                      "adjust_borrowed(b, self.Tail, heads, sg, s, Cm, q0, q1, R, True)\n    "
                      "b.cswap(s, p1, q0)")
    namespace = dict(namespace, adjust_borrowed=adjust_borrowed)
    exec(compile(fwd, "<borrowed projective seed forward>", "exec"), namespace)
    exec(compile(ret, "<borrowed projective seed return>", "exec"), namespace)
    end.SeqEnd.forward = namespace["forward"]
    end.SeqEnd.reverse = namespace["reverse"]
