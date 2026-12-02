"""Install and build two projective terminal gauges in the editable public 889-qubit DQI decoder."""
from __future__ import annotations

import argparse
from hashlib import file_digest
import inspect
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import textwrap
from contextlib import contextmanager


RAW = "e5f9cc1169db6630ca9d4210302a50808b1b280ae5707c62fe9a260ae1191a4f"


def install_reference(v7):
    """Normalize the native five-word seed by the true final leading coefficient."""
    import kickmix as km
    import endnode as end
    import multi_qphase
    from norm_division import divide
    from tower_inverse import kernel, phase_product, xor_product

    forward = end.SeqEnd.forward
    reverse = end.SeqEnd.reverse
    key_prefix = v7.emit_key_prefix
    pending = []

    def transfer(builder, heads, n, d, inverse=False):
        for head in heads if inverse else reversed(heads):
            if inverse:
                n, d = d, n
            xor_product(builder, head[12:], d, n)
            if not inverse:
                n, d = d, n
        return n, d

    @contextmanager
    def choose_unit(builder, tail, raw):
        zero = builder.alloc_qubits(1)[0]
        tail.zero_xor(builder, raw, zero)
        builder.cx(zero, raw[0])
        yield raw
        builder.cx(zero, raw[0])
        tail.erase_zero_flag(builder, raw, zero)
        builder.free(km.array([zero]))

    def open_seed(owner, builder, heads, *args, **kwargs):
        n, d, record = forward(owner, builder, heads, *args, **kwargs)
        top_n = builder.alloc_qubits(12)
        top_d = builder.alloc_qubits(12)
        builder.cx(n[1], top_n)
        builder.cx(d[2], top_d)
        top_n, top_d = transfer(builder, heads, top_n, top_d)
        mask = end.hmr_word(builder, top_n)
        with choose_unit(builder, owner.Tail, top_d) as unit:
            divide(builder, list(n) + list(d), unit)
        record["radial_raw_d"] = top_d
        pending.append((owner, mask, top_d))
        return n, d, record

    def finish_key(builder, *args, **kwargs):
        result = key_prefix(builder, *args, **kwargs)
        owner, mask, top_d = pending.pop()
        with choose_unit(builder, owner.Tail, top_d) as unit:
            phase_product(builder, result["N"][-1], unit, mask, kernel(12))
        builder.free(mask)
        builder.info_tag("@radial:monic-middle")
        return result

    def close_seed(owner, builder, heads, n, d, record, *args, **kwargs):
        top_d = record.pop("radial_raw_d")
        words = list(n) + list(d)
        with choose_unit(builder, owner.Tail, top_d) as unit:
            masks = end.scale_words(builder, words, unit)
            multi_qphase.emit(builder, unit, list(zip(words, masks)))
            for mask in masks:
                builder.free(mask)
        n1, d1 = transfer(builder, heads, n[1], d[2])
        builder.cx(d1, top_d)
        builder.free(top_d)
        transfer(builder, heads, n1, d1, True)
        return reverse(owner, builder, heads, n, d, record, *args, **kwargs)

    end.SeqEnd.forward = open_seed
    end.SeqEnd.reverse = close_seed
    v7.emit_key_prefix = finish_key


def replace_one(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"Expected exactly one source anchor {old!r}")
    return source.replace(old, new)


def replace_region(source, begin, end, replacement, *, after=""):
    start = source.index(begin, source.index(after))
    stop = source.index(end, start)
    start_line = source.rfind("\n", 0, start) + 1
    end_line = source.rfind("\n", 0, stop) + 1
    leading = source[start_line:start]
    if leading.strip():
        raise ValueError(f"Expected a statement at {begin!r}")
    block = textwrap.indent(textwrap.dedent(replacement).strip("\n"), leading)
    return source[:start_line] + block + "\n" + source[end_line:]


def install_direct(v7):
    """Use a unit infinity endpoint and normalize the scalar already consumed by F10."""
    import kickmix as km
    import endnode as end
    import multi_qphase
    from norm_division import divide

    def multiply_cleanly(builder, words, unit):
        masks = end.scale_words(builder, words, unit)
        multi_qphase.emit(builder, unit, list(zip(words, masks)))
        for mask in masks:
            builder.free(mask)

    def adjust(builder, tail, heads, unit, s, h, p, inverse):
        regular = builder.alloc_qubits(1)[0]
        builder.cx(s, regular)
        builder.cx(h, regular)

        def add_escrow():
            zero = builder.alloc_qubits(1)[0]
            tail.zero_xor(builder, heads[18], zero)
            selected = builder.alloc_qubits(1)[0]
            builder.init_and(zero, h, selected)
            for source, target in zip(heads[17][12:], unit):
                builder.ccx(selected, source, target)
            builder.del_and(zero, h, selected)
            builder.free(km.array([selected]))
            tail.erase_zero_flag(builder, heads[18], zero)
            builder.free(km.array([zero]))

        if not inverse:
            add_escrow()
        gamma = builder.alloc_qubits(12)
        for source, target in zip(p, gamma):
            builder.init_and(regular, source, target)
        builder.x(gamma[0])
        builder.cx(s, gamma[0])
        builder.cx(h, gamma[11])
        if inverse:
            multiply_cleanly(builder, [unit], gamma)
        else:
            divide(builder, [unit], gamma)
        builder.cx(h, gamma[11])
        builder.cx(s, gamma[0])
        builder.x(gamma[0])
        for source, target in zip(p, gamma):
            builder.del_and(regular, source, target)
        builder.free(gamma)
        if inverse:
            add_escrow()
        builder.cx(h, regular)
        builder.cx(s, regular)
        builder.free(km.array([regular]))

    def adjust_return(builder, tail, heads, unit, s, cm, p):
        h = builder.alloc_qubits(1)[0]
        builder.init_and(s, cm, h)
        adjust(builder, tail, heads, unit, s, h, p, True)
        builder.del_and(s, cm, h)
        builder.free(km.array([h]))

    fwd = textwrap.dedent(inspect.getsource(end.SeqEnd.forward))
    fwd = replace_region(fwd, "T = ci22(b, U);", "a, bw = dA, eA", """
        saved_u = b.alloc_qubits(12)
        b.swap(U, saved_u)
        b.x(U[0])
        T = U
        gauge_divide(b, (dA, eA), saved_u)
        R['radial_U'] = saved_u
    """)
    fwd = replace_region(fwd, "Ui = ci22(b, u);", "v2, w2 = d2, e2", """
        Ui = u
        gauge_divide(b, (d2, e2), u)
    """)
    fwd = replace_one(fwd, "b.cswap(C, p0, p1)",
                      "adjust(b, self.Tail, heads, Ui, s, h, q0, False)\n    b.cswap(C, p0, p1)")
    ret = textwrap.dedent(inspect.getsource(end.SeqEnd.reverse))
    ret = replace_region(ret, "if b.num_allocated_qubits + 24 > 889:", "c0 = one(b)", """
        u = Ui
        multiply_cleanly(b, (v2, w2), u)
        n2, d2, e2 = u, v2, w2
    """, after="mCk = hmr_word")
    ret = replace_region(ret, "if b.num_allocated_qubits + 24 > 889:", "nA, dA, eA = U, a, bw", """
        U = T
        saved_u = R.pop('radial_U')
        b.x(U[0])
        b.swap(U, saved_u)
        b.free(saved_u)
        multiply_cleanly(b, (a, bw), U)
    """, after="# inverse of F4")
    ret = replace_one(ret, "b.cswap(C, p0, p1)",
                      "b.cswap(C, p0, p1)\n    adjust_return(b, self.Tail, heads, sg, s, Cm, q0)")
    namespace = dict(end.__dict__, adjust=adjust, adjust_return=adjust_return,
                     multiply_cleanly=multiply_cleanly, gauge_divide=divide)
    exec(compile(fwd, "<direct projective seed forward>", "exec"), namespace)
    exec(compile(ret, "<direct projective seed return>", "exec"), namespace)
    end.SeqEnd.forward = namespace["forward"]
    end.SeqEnd.reverse = namespace["reverse"]
    return namespace, fwd, ret


def install_reciprocal(v7):
    from reciprocal_endpoint import install
    install(v7)


def install_narrow(v7):
    from narrow_projective_key import install
    install(v7)


def install_narrow901(v7):
    from narrow_projective_key import install
    install(v7, tight=True)


def build(source_build, official, out, mode, mixed_places=None):
    if mixed_places is not None:
        if mixed_places not in range(4) or mode == "reciprocal":
            raise ValueError("The mixed finish needs a monic gauge and zero through three displaced places")
        chart_source = Path(__file__).resolve().parent.parent / "leaderboard_run"
        if not (chart_source / "native_quotient_chart.py").is_file():
            raise FileNotFoundError(f"Expected the sibling finish generator at {chart_source}")
    with (source_build / "full.kmb").open("rb") as stream:
        if file_digest(stream, "sha256").hexdigest() != RAW:
            raise ValueError("Expected the reproduced 889-qubit source build")
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        code = work / "code"
        shutil.copytree(source_build / "code", code)
        source = (code / "component.py").read_text(encoding="utf-8")
        source = replace_one(source, "Path('/tmp/conf_build')", f"Path({str(work / 'sources')!r})")
        source = replace_one(source, "a.mode = 'full'; a.maxq = 889", "a.mode = 'full'; a.maxq = 930")
        old = "import atexit,held_scalar_handoffs;atexit.register(held_scalar_handoffs.install(V7,a.out,False,False,True))"
        if mode != "reciprocal":
            source = replace_one(source, old, "pass  # Restore each native scalar phase at its original site.")
        if mixed_places is not None:
            hook = "import held_stage_hook;held_stage_hook.install"
            overlay = (f"sys.path.insert(0, {str(chart_source)!r});"
                       f"import native_quotient_chart;native_quotient_chart.install({mixed_places});")
            source = replace_one(source, hook, overlay + hook)
        lines = source.splitlines()
        for prefix in ("old_ext.write_text(_ap(", "import symmetric_debts;symmetric_debts.fix(", "terminal_guard.patch(CODE/"):
            matches = [line for line in lines if line.strip().startswith(prefix)]
            if len(matches) != 1:
                raise ValueError(f"Expected one installed upstream source transform {prefix!r}")
            lines.remove(matches[0])
        source = "\n".join(lines) + "\n"
        marker = """original_prefix = V7.emit_key_prefix
    original_closing = V7.emit_key_closing
    def marked_prefix(*args, **kwargs):
        result = original_prefix(*args, **kwargs)
        b.info_tag('@stage:DQI_RESEARCH_AFTER_KEY_PREFIX')
        return result
    def marked_closing(*args, **kwargs):
        b.info_tag('@stage:DQI_RESEARCH_BEFORE_KEY_CLOSING')
        return original_closing(*args, **kwargs)
    V7.emit_key_prefix = marked_prefix
    V7.emit_key_closing = marked_closing"""
        begin = source.index("elif a.mode == 'full':")
        tail = source[begin:]
        point = "V7.emit(b, S, E, j_min=15, scan_positions=4095, stage=lambda m: None)"
        insertion = (
            f"sys.path.insert(0, {str(Path(__file__).resolve().parent)!r})\n    "
            f"import projective_key\n    projective_key.install_{mode}(V7)\n    "
            + marker + "\n    " + point.replace("lambda m: None", "lambda m: b.info_tag(f'@stage:{m}')")
        )
        source = source[:begin] + replace_one(tail, point, insertion)
        driver = code / "component.py"
        driver.write_text(source, encoding="utf-8")
        subprocess.run([sys.executable, "-I", "-B", str(driver), "--src", str(source_build / "src"),
                        "--official", str(official), "--out", str(out), "fullnp"],
                       cwd=source_build, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source_build", type=Path)
    parser.add_argument("official", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--mode", choices=("reference", "direct", "narrow", "narrow901", "reciprocal"), default="reference")
    parser.add_argument("--mixed-places", type=int, choices=range(4), metavar="{0,1,2,3}")
    args = parser.parse_args()
    build(args.source_build.resolve(), args.official.resolve(), args.out.resolve(), args.mode, args.mixed_places)
