"""Build the exact Clifford-reduced chemistry component from pinned real assets.

No notebook or external generator is executed. Source ZIP entries are read by
their exact allowlisted names and hashes. All rewrites are checked before the
candidate is serialized. This changes CNOT count, not the competition's priced
Toffoli count, normalization or qubit count.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import sys
import time
import zipfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "chemistry"))
from cancel_commuting_xor import canonical_bytes, optimize, verify_witness
from resynthesize_affine_blocks import resynthesize


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def counts(text):
    return Counter(p[0] for line in text.splitlines() if (p := line.split()))


def load_sources(archive, manifest_path):
    manifest = json.loads(manifest_path.read_text())
    raw = archive.read_bytes()
    if digest(raw) != manifest["archive_sha256"]:
        raise ValueError("Source archive SHA-256 does not match the pinned manifest")
    data = {}
    expected = {f"dfthcsos/angle_k_{k}.kmb" for k in range(15)} | {"dfthcsos/submission.npz"}
    if set(manifest["files"]) != expected:
        raise ValueError("Manifest does not describe the exact supported component")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        if set(z.namelist()) != expected or len(z.namelist()) != len(expected):
            raise ValueError("Source archive contains missing, duplicate or unexpected members")
        for name in sorted(expected):
            value = z.read(name)
            pin = manifest["files"][name]
            if len(value) != pin["bytes"] or digest(value) != pin["sha256"]:
                raise ValueError(f"Source asset mismatch: {name}")
            data[name] = value
    return data, manifest


def build(archive, manifest_path, output):
    import kickmix
    started = time.perf_counter()
    data, manifest = load_sources(archive, manifest_path)
    output.mkdir(parents=True, exist_ok=True)
    component = output / "dfthcsos"
    component.mkdir(exist_ok=True)
    expected_names = {f"angle_k_{k}.kmb" for k in range(15)} | {"submission.npz"}
    unexpected = {p.name for p in component.iterdir()} - expected_names
    if unexpected:
        raise ValueError(f"Output has unexpected entries; choose a clean directory: {sorted(unexpected)}")
    # A separate output directory prevents mixing a previous .kmx with .kmb.
    if any(component.glob("*.kmx")):
        raise ValueError("Output has .kmx files; choose a clean directory for one-format packaging")
    reports = []
    for k in range(15):
        tick = time.perf_counter()
        name = f"dfthcsos/angle_k_{k}.kmb"
        original = canonical_bytes(data[name])
        reduced, w1 = optimize(original)
        proof1 = verify_witness(original, reduced, w1)
        resynth, blocks = resynthesize(reduced, max_active=6)
        final, w2 = optimize(resynth)
        proof2 = verify_witness(resynth, final, w2)
        before, after = counts(original), counts(final)
        unchanged = set(before) | set(after)
        unchanged -= {"X", "CX"}
        if any(before[g] != after[g] for g in unchanged):
            raise AssertionError("A non-affine operation count changed")
        c = kickmix.Circuit.from_file(io.BytesIO(final.encode()), format="kmx")
        binary = io.BytesIO()
        c.to_file(binary, format="kmb")
        candidate = binary.getvalue()
        reparsed = canonical_bytes(candidate)
        # The actual serialized circuit, not an unparsed source string, is bound.
        if reparsed != canonical_bytes(final.encode(), "kmx"):
            raise AssertionError("Binary reserialization changed canonical instructions")
        if counts(reparsed) != after:
            raise AssertionError("Canonical reserialization changed operation counts")
        target = component / f"angle_k_{k}.kmb"
        target.write_bytes(candidate)
        row = {"batch": k, "source_sha256": digest(data[name]),
               "source_canonical_sha256": digest(original.encode()),
               "candidate_sha256": digest(candidate),
               "candidate_canonical_sha256": digest(reparsed.encode()),
               "before": dict(before), "after": dict(after),
               "cancellation_proofs": [proof1, proof2],
               "affine_blocks_checked": len(blocks),
               "affine_blocks_improved": sum(r["before"] > r["after"] for r in blocks),
               "seconds": time.perf_counter() - tick}
        reports.append(row)
        print(json.dumps({"batch": k, "CX_before": before["CX"], "CX_after": after["CX"]}), flush=True)
    npz = data["dfthcsos/submission.npz"]
    (component / "submission.npz").write_bytes(npz)
    before_total, after_total = Counter(), Counter()
    for row in reports:
        before_total.update(row["before"])
        after_total.update(row["after"])
    output_archive = output / "chemistry_candidate.zip"
    with zipfile.ZipFile(output_archive, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        files = [(f"dfthcsos/{name}", (component / name).read_bytes()) for name in sorted(expected_names)]
        for name in ("NOTICE.md", "LICENSE"):
            if (ROOT / name).exists():
                files.append((name, (ROOT / name).read_bytes()))
        for name, raw in files:
            entry = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            entry.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(entry, raw)
    scripts = [Path(__file__), ROOT / "chemistry/cancel_commuting_xor.py", ROOT / "chemistry/resynthesize_affine_blocks.py"]
    result = {"status": "PASS_EXACT_CIRCUIT_REWRITES", "official_verifier": False,
              "official_score_claimed": False, "priced_resources_changed": False,
              "score_caveat": "No systematic priced-cost improvement is claimed. Changed hashes or measurement scheduling can change finite sampled scores.",
              "source_archive_sha256": manifest["archive_sha256"],
              "candidate_archive_sha256": digest(output_archive.read_bytes()),
              "unchanged_npz_sha256": digest(npz),
              "source_bindings": {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in scripts},
              "parser": {"version": getattr(kickmix, "__version__", None),
                         "module_sha256": digest(Path(kickmix.__file__).read_bytes())},
              "before_total": dict(before_total), "after_total": dict(after_total),
              "CNOT_reduction": before_total["CX"] - after_total["CX"],
              "CNOT_reduction_fraction": 1 - after_total["CX"] / before_total["CX"],
              "total_operation_reduction": sum(before_total.values()) - sum(after_total.values()),
              "Toffoli_per_pass": before_total["CCX"] + before_total["CCZ"],
              "seconds": time.perf_counter() - started,
              "scope": "Universal operator/instrument identities; all non-affine instructions retained. Cost consequences still require the organizer verifier. The candidate contains only chemistry, not a complete three-task submission.",
              "loaders": reports}
    (output / "build_receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--source", type=Path, default=ROOT / "reference_inputs/chemistry_source.zip")
    ap.add_argument("--manifest", type=Path, default=ROOT / "reference_inputs/SOURCE_MANIFEST.json")
    ap.add_argument("--output", type=Path, default=ROOT / "outputs")
    args = ap.parse_args()
    report = build(args.source, args.manifest, args.output)
    print(json.dumps({k: report[k] for k in ("status", "CNOT_reduction", "CNOT_reduction_fraction", "Toffoli_per_pass", "seconds")}, indent=2))


if __name__ == "__main__":
    main()
