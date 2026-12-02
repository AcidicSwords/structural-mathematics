"""Rebuild the public 889Q decoder with transparent stage markers and stream a charged-gate ledger."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


RAW_SHA256 = "e5f9cc1169db6630ca9d4210302a50808b1b280ae5707c62fe9a260ae1191a4f"
FINAL_SHA256 = "3c03fa53dd86be8e2ea3caa5d37597d371bc49426605a57a6ae8d31adc3c2ef3"
MARK_OPEN = b'INFO_TAG "@charged-start:'
MARK_CLOSE = b'INFO_TAG "@charged-end:'
WRAPPER = """import held_stage_hook
    def audit_wrap(owner,name,label):
        original=owner[name]
        def marked(builder,*args,**kwargs):
            index=getattr(marked,'index',0)
            marked.index=index+1
            token=f'{label}|{index}|{builder.num_allocated_qubits}'
            builder.info_tag('@charged-start:'+token)
            result=original(builder,*args,**kwargs)
            builder.info_tag('@charged-end:'+token)
            return result
        owner[name]=marked
    held_stage_hook.wrap=audit_wrap
    held_stage_hook.install(V7,CE,a.out,'joint',True,'timed-mask')"""
EXPORT = """import kickmix as km,sys
km.Circuit.from_file(sys.argv[1]).to_file('/dev/stdout',format='kmx')"""


def sha256(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def tag_driver(build, official, work):
    # The public full build already installed its three on-disk source transformations.
    shadow = work / "code"
    shutil.copytree(build / "code", shadow)
    driver = shadow / "component.py"
    source = driver.read_text(encoding="utf-8")
    replacements = {
        "Path('/tmp/conf_build')": f"Path({str(work / 'source-extraction')!r})",
        "import held_stage_hook;held_stage_hook.install(V7,CE,a.out,'joint',False,'timed-mask')": WRAPPER,
    }
    for original, replacement in replacements.items():
        if source.count(original) != 1:
            raise ValueError(f"Expected one pinned source hook matching {original!r}")
        source = source.replace(original, replacement)
    skip = ("old_ext.write_text(_ap(", "import symmetric_debts;symmetric_debts.fix(",
            "terminal_guard.patch(CODE/")
    lines = source.splitlines()
    for prefix in skip:
        if sum(line.strip().startswith(prefix) for line in lines) != 1:
            raise ValueError(f"Missing pinned installation step {prefix!r}")
    driver.write_text("\n".join(line for line in lines if not line.strip().startswith(skip)) + "\n",
                      encoding="utf-8")
    output = work / "output"
    output.mkdir()
    command = [sys.executable, "-I", "-B", str(driver), "--src", str(build / "src"),
               "--official", str(official), "--out", str(output), "fullnp"]
    subprocess.run(command, check=True, cwd=build, stdout=sys.stderr)
    return output


def stream_ledger(kmb):
    hasher = hashlib.sha256()
    stack = []
    exclusive = defaultdict(Counter)
    inclusive = defaultdict(Counter)
    maps = []
    depth = 0
    with subprocess.Popen([sys.executable, "-c", EXPORT, str(kmb)], stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            if line.startswith(MARK_OPEN):
                token = line[len(MARK_OPEN):].rstrip(b'"\r\n').decode("ascii")
                name, index, entry = token.split("|")
                stack.append((token, name, int(index), int(entry), Counter(), Counter()))
                continue
            if line.startswith(MARK_CLOSE):
                token = line[len(MARK_CLOSE):].rstrip(b'"\r\n').decode("ascii")
                previous, name, index, entry, local, total = stack.pop()
                assert token == previous
                exclusive[name].update(local)
                if not any(frame[1] == name for frame in stack):
                    inclusive[name].update(total)
                if stack:
                    stack[-1][-1].update(total)
                if name == "finish_map":
                    maps.append(dict(call=index, entry_live_qubits=entry, **total))
                continue
            hasher.update(line)
            if line.startswith(b"PUSH_CONDITION"):
                depth += 1
            elif line.startswith(b"POP_CONDITION"):
                depth -= 1
            elif stack and line.startswith((b"CCX ", b"CCZ ")):
                guard = "conditional" if depth or b" if b" in line else "unconditional"
                stack[-1][-1][guard] += 1
                stack[-1][-2][guard] += 1
        if proc.wait():
            raise RuntimeError("Canonical Kickmix text export failed")
    assert not stack and not depth
    return hasher.hexdigest(), dict(inclusive), dict(exclusive), maps


def audit(build, official, temp_parent):
    raw = build / "full.kmb"
    final = build / "dqi.kmb"
    assert sha256(raw) == RAW_SHA256 and sha256(final) == FINAL_SHA256
    canonical, _, _, _ = stream_ledger(raw)
    with TemporaryDirectory(dir=temp_parent) as tmp:
        marked = tag_driver(build, official, Path(tmp))
        transparent, inc, excl, maps = stream_ledger(marked / "full.kmb")
    assert transparent == canonical, (transparent, canonical)
    assert inc["emit_key_prefix"] == {"unconditional": 90347}
    assert inc["emit_key_closing"] == {"unconditional": 101633, "conditional": 3970}
    return dict(raw_kmb_sha256=RAW_SHA256, final_kmb_sha256=FINAL_SHA256,
                canonical_kmx_sha256=canonical, marker_stripped_kmx_sha256=transparent,
                qubits=889, raw_static_toffoli_like=333740, final_static_toffoli_like=333684,
                packed_converter_calls=maps, inclusive=inc, exclusive=excl,
                postpass_static_removals=dict(retained_products=52, and_merge=4))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="completed upstream fullnp build containing full.kmb and dqi.kmb")
    parser.add_argument("official", type=Path, help="organizer root containing kickmix/ and verifiers/")
    parser.add_argument("--scratch", type=Path, help="filesystem for the temporary build (about 0.6 GB)")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(audit(args.build.resolve(), args.official.resolve(), args.scratch), indent=2) + "\n"
    if args.output:
        args.output.write_text(result, encoding="utf-8")
    print(result, end="")
