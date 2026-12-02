"""Read-only bridge to pinned public loader-recovery code on the actual family.

The public family CLI assumes eight-bit words. This adapter calls the reviewed
lower-level functions with the actual seven-bit contract and independently
constructs the actual transition deltas. It emits no loader and imports no
notebook. The optional upstream checkout is never modified.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

import numpy as np

from covariance_certificate import SOURCE, SOURCE_SHA, read_arrays


UPSTREAM_COMMIT = "cd4b30f6806b13096ab0d30946f38c8c9548dfa7"
UPSTREAM_MODULES = {
    "gauge": "99988b6aa1a357c2429952af087d7ea0caab73c5e0db869a6d390f952910c5e5",
    "recover": "1213af65a4847b74cec9fc452ff4a669b39a0d3f79f61620682e111ce7684856",
    "lowcache": "e4c14cf30b6df2dac668d16d75cdb92fa2bfa50ac890ad400b04b1bd9ce740bc",
}


def run(upstream: Path) -> dict:
    commit = subprocess.run(["git", "-C", str(upstream), "rev-parse", "HEAD"],
                            check=True, capture_output=True, text=True).stdout.strip()
    if commit != UPSTREAM_COMMIT:
        raise ValueError("Upstream checkout is not the reviewed commit")
    module_path = upstream / "tools/dfthc-refit"
    paths = {name: module_path / (name + ".py") for name in ("gauge", "recover", "lowcache")}
    hashes = {name: hashlib.sha256(path.read_bytes()).hexdigest() for name, path in paths.items()}
    if hashes != UPSTREAM_MODULES:
        raise ValueError("Reviewed upstream module bytes changed")
    sys.path.insert(0, str(module_path))
    gauge = importlib.import_module("gauge")
    recover = importlib.import_module("recover")
    lowcache = importlib.import_module("lowcache")
    recover.GF2_BACKEND = "python"
    import kickmix as km
    arrays, source_hash = read_arrays(SOURCE)
    if source_hash != SOURCE_SHA:
        raise ValueError("Pinned source NPZ changed")
    words = arrays["angle_words"]
    brot, n_words = 7, 5
    convention = gauge.word_conventions(words, arrays["tree_edges"], brot)
    # Loss of projector invariance is large and is independently checked here.
    vectors = gauge.decode(words, arrays["tree_edges"], brot)
    canonical = gauge.decode(gauge.canonical_words(words, brot), arrays["tree_edges"], brot)
    projectors_changed = int(np.sum(np.max(np.abs(vectors[:, :, None] * vectors[:, None, :]
                                                   - canonical[:, :, None] * canonical[:, None, :]), axis=(1, 2)) > 1e-6))
    rows = []
    with tempfile.TemporaryDirectory() as temp, zipfile.ZipFile(SOURCE) as archive:
        for k in range(15):
            name = f"dfthcsos/angle_k_{k}.kmb"
            payload = archive.read(name)
            path = Path(temp) / f"angle_k_{k}.kmb"
            path.write_bytes(payload)
            circuit, regs, ops = recover.read_loader(km, path)
            if any(len(regs[f"word_{j}"]) != brot for j in range(n_words)):
                raise ValueError("Circuit word width differs from explicit adapter contract")
            pair = gauge.slot_gauge(words, k, n_words, brot=brot)
            if pair is None:
                raise ValueError("Stored gauge pattern is not a low-address function")
            pin, pout = pair
            free = gauge.free_monomials(pin, pout)
            masks = [sum(1 << term for term in lowcache.anf_terms(pin[:, j])) for j in range(n_words)]
            delta = words[:, k * n_words:(k + 1) * n_words].copy()
            if k:
                delta ^= words[:, (k - 1) * n_words:k * n_words]
            full_delta = np.pad(delta, ((0, -len(delta) % 16), (0, 0)))
            low_rank = lowcache.low_rank(full_delta, brot=brot)
            row = {"slot": k, "source_sha256": hashlib.sha256(payload).hexdigest(),
                   "toffoli_like": int(circuit.operation_statistics().num_toffoli_like),
                   "free_source_word_to_monomial": {str(j): int(m) for j, m in free.items()},
                   "mixed_low_rank": low_rank, "conditional_low_cache_floor": 11 - len(free),
                   "floor_proved_in_cached_product_model": low_rank == 15}
            try:
                rec = recover.recover_terms(regs, ops, brot=brot, gauge_in=masks)
                count = len(full_delta)
                truth = recover.truth_table(rec, count, brot=brot)
                frame = recover.frame_map(rec["frame"], rec["selection"], count)
                equal = np.array_equal(truth[frame[:len(words)]], delta)
                if not equal:
                    raise AssertionError("Recovered symbolic function does not match actual transition delta")
                low_caches = sum(int(item["low"]) for item in rec["caches"])
                row.update(recovery_status="EXACT_TRANSITION_FUNCTION_MATCH", low_caches=low_caches,
                           all_caches=len(rec["caches"]), product_count=len(rec["terms"]),
                           low_cache_gap=low_caches - (11 - len(free)),
                           low_groups=rec["low_groups"], real_addresses_checked=len(words))
            except (AssertionError, ValueError) as error:
                row.update(recovery_status="UNSUPPORTED_RECOVERY", reason=str(error))
            rows.append(row)
    convention.pop("pattern_group", None)
    return {"status": "COMPLETE_READ_ONLY_CURRENT_FAMILY_SCREEN", "source_npz_sha256": source_hash,
            "source_archive_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
            "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "upstream_repository": "https://github.com/manwithacat/vqcc-tools",
            "upstream_commit": UPSTREAM_COMMIT, "upstream_module_sha256": hashes,
            "upstream_license": "Apache-2.0; external code imported read-only, not redistributed here",
            "actual_angle_bits": brot, "convention": convention,
            "independent_projector_changed_rows": projectors_changed,
            "seven_bit_adapter_reason": "Higher-level CLI and slot_lowcache assume eight-bit words; direct functions receive brot=7.",
            "rows": rows,
            "total_current_toffoli_like": sum(row["toffoli_like"] for row in rows),
            "total_low_cache_floor": sum(row["conditional_low_cache_floor"] for row in rows),
            "total_recovered_low_cache_gap": (sum(row["low_cache_gap"] for row in rows)
                                             if all("low_cache_gap" in row for row in rows) else None),
            "all_recovered": all(row["recovery_status"] == "EXACT_TRANSITION_FUNCTION_MATCH" for row in rows),
            "official_verifier_ran": False, "scored_candidate_emitted": False,
            "scope": "The floor only concerns low monomial sources in the stated cached-product model; it is not a general Toffoli lower bound or a phase-correctness check."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("loader_context_audit.json"))
    args = parser.parse_args()
    result = run(args.upstream)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in ("status", "convention", "rows", "total_current_toffoli_like", "total_low_cache_floor", "total_recovered_low_cache_gap", "all_recovered")}, indent=2))
