"""Generate or compare the reviewed proof ledger, dependency edges and contract index."""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
HANDOFF_MANIFEST = "8d6d0289ac805abb14b98a13c27de876a1b98df274ce7de0bfa5a4c2ef6ae7d2"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M)
REFERENCES = re.compile(r"^project-deps (\S+) \[([^\]]*)\]$", re.M)
SOURCE_THEOREM = re.compile(r"^(?:@\[[^\]]+\]\s*)*(?:protected\s+)?(?:theorem|lemma)\s+([\w']+)")


def read(path):
    return path.read_text(encoding="utf-8-sig")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def formatted(value):
    return json.dumps(value, indent=2, ensure_ascii=False) + "\n"


def proof_sources():
    """Find the full source ranges, including blank lines inside a proof."""
    sources = {}
    paths = sorted((ROOT / "formal/SpectralCertificates").glob("*.lean"))
    for path in [*paths, ROOT / "formal/ReplayCompression.lean"]:
        lines = read(path).splitlines()
        for index, line in enumerate(lines):
            match = SOURCE_THEOREM.match(line)
            if not match:
                continue
            # The project indents every continuation of a top-level theorem.
            last = index
            for i in range(index + 1, len(lines)):
                if lines[i] and not lines[i][0].isspace():
                    break
                if lines[i].strip():
                    last = i
            key = (path.stem, match[1])
            if key in sources:
                raise ValueError(f"Duplicate source theorem {key}")
            sources[key] = (path, [index + 1, last + 1])
    return sources


def assemble(audit, fixture):
    if digest(ROOT / "MANIFEST.sha256") != HANDOFF_MANIFEST:
        raise ValueError("The manifest differs from the original handoff.")
    reviews = json.loads(read(ROOT / "docs/proof_reviews.json"))
    scope = json.loads(read(ROOT / "docs/contract_scope.json"))
    catalog = json.loads(read(ROOT / "docs/formalization_ledger.json"))["records"]
    by_id = {r["id"]: r for r in catalog}
    if scope["remaining_review"].keys() != by_id.keys():
        raise ValueError("Every source record requires an individual scope review")
    kernel = re.search(r"^Kernel replay passed for ([1-9]\d*) project declarations", audit, re.M)
    if not kernel or ": error:" in audit + fixture or "sorryAx" in audit + fixture:
        raise ValueError("Expected completed kernel and fixture checks")
    output = audit + "\n" + fixture
    deps = {n: [d.strip() for d in items.split(",") if d.strip()] for n, items in REFERENCES.findall(output)}
    source = proof_sources()
    records, seen, files = [], set(), set()
    for match in AXIOMS.finditer(output):
        full, axioms = match.groups()
        review = reviews["theorems"].get(full)
        if not review or full in seen or full not in deps:
            raise ValueError(f"Missing, duplicate or unreviewed declaration {full}")
        seen.add(full)
        ax = axioms.split(", ") if axioms else []
        if set(ax) - ALLOWED_AXIOMS:
            raise ValueError(f"Unexpected axioms for {full}: {ax}")
        start = re.search("^" + re.escape(full) + r"(?=[.\s])", output[:match.start()], re.M)
        if start is None:
            raise ValueError(f"Missing elaborated type for {full}")
        group = review["module"]
        path, lines = source.pop((group, full.rsplit(".", 1)[-1]))
        if not set(review["contracts"]) <= by_id.keys():
            raise ValueError(f"Unknown contract for {full}")
        file = path.relative_to(ROOT).as_posix()
        files.add(file)
        records.append({"declaration": full, "contract_ids": review["contracts"], "group": group,
            "file": file, "lines": lines, "statement_review": review["statement"],
            "elaborated_type": output[start.start():match.start()].strip(),
            "axioms": ax, "project_dependencies": deps[full]})
    if source or seen != reviews["theorems"].keys():
        raise ValueError(f"Missing theorem checks or reviews: {source.keys()}, {seen ^ reviews['theorems'].keys()}")
    principals = scope["principal_theorems"]
    coverage = defaultdict(list)
    for r in records:
        for cid in r["contract_ids"]:
            coverage[cid].append(r)
    for cid, names in principals.items():
        if not names or not set(names) <= {r["declaration"] for r in coverage[cid]}:
            raise ValueError(f"Missing principal theorem for {cid}")
    files.update({"formal/Audit.lean", "formal/lake-manifest.json", "formal/lean-toolchain",
                  "formal/SpectralCertificates.lean", "formal/SpectralCertificates/Workbench.lean",
                  "evidence/compression_certificates.json", "docs/proof_reviews.json", "docs/contract_scope.json"})
    anchors = {cid: {k: r[k] for k in ("file", "lines", "sha256", "prerequisites")}
               for cid, r in by_id.items() if cid in coverage}
    ledger = {
        "schema": 2,
        "original_release_zip_sha256": "8f2ee11ab114a69d3aaad1508856fe309245b9f16531ae49b9474ffff7e77744",
        "original_manifest_sha256": HANDOFF_MANIFEST,
        "release_ledger": "docs/formalization_ledger.json",
        "indexed_contracts": len(catalog), "principal_theorems_verified": principals,
        "complete_indexed_contracts_verified": [],
        "scope": "Principal mathematical statements are reviewed within the hypotheses in the elaborated types. Whole source records may include additional construction, implementation, complexity or research claims.",
        "kernel_replayed_library_declarations": int(kernel[1]),
        "build_evidence": ["verification/starter-build.log", "verification/workbench-build.log"],
        "type_and_axiom_evidence": ["verification/axioms-and-kernel.log", "verification/lean-fixture.log"],
        "reviewed_files": {p: digest(ROOT / p) for p in sorted(files)},
        "written_contracts": anchors, "groups": reviews["groups"], "declarations": records
    }
    edges = set()
    for r in records:
        name = r["declaration"]
        edges.update((d, name, "lean_constant_reference") for d in r["project_dependencies"])
        for cid in r["contract_ids"]:
            relation = "principal_statement" if name in principals.get(cid, []) else "partial_coverage"
            edges.add((name, cid, relation))
    dep_text = "dependency\tdependent\trelation\n" + "".join("\t".join(row) + "\n" for row in sorted(edges))
    return {"docs/workbench_ledger.json": formatted(ledger), "docs/workbench_dependencies.tsv": dep_text,
            "docs/CONTRACTS.md": contract_index(catalog, scope, coverage, records, kernel[1])}


def contract_index(catalog, scope, coverage, records, kernel_count):
    principal = scope["principal_theorems"]
    lines = ["# Mathematical contract index", "",
        f"The supplied handoff contains {len(catalog)} records. The active project has {len(records)} named Lean theorems mapped to {len(coverage)} records. A fresh Lean environment rechecked {kernel_count} compiled library declarations. Four named theorems replay one retained finite certificate directly from JSON.", "",
        "Each source link opens the versioned written statement and proof. The named Lean links open the checked proofs. Each declaration’s exact elaborated hypotheses, axioms and project dependencies appear in the [proof ledger](workbench_ledger.json). Written dependency and context relationships retain their original labels in the [source dependency table](dependencies.tsv).",
        "", "Two entries have checked principal mathematical statements under the inputs specified below. “Partial” identifies a local lemma, a subtheorem or a finite instance. “Source only” records a written or historical item with no mapped Lean theorem in this workbench. The immutable release ledger retains its original status. [Definitions](DEFINITIONS.md) · [Proof history](PROOF_HISTORY.md)", ""]
    families = defaultdict(list)
    for record in catalog:
        families[record["id"].split(".")[0]].append(record)
    for family, items in families.items():
        lines.extend([f"## {family}", ""])
        for item in items:
            cid = item["id"]
            lo, hi = item["lines"]
            state = "Principal statement checked" if cid in principal else "Partial" if cid in coverage else "Source only"
            src = f"../{item['file']}?plain=1#L{lo}-L{hi}"
            lines.extend([f"### {cid} · {item['title']}", "",
                f"**{state}.** {scope['remaining_review'][cid]}", "",
                f"[Written statement and proof, lines {lo}–{hi}]({src})"])
            if item["prerequisites"]:
                lines.append("Registered prerequisites include " + ", ".join(item["prerequisites"]) + ".")
            if cid in coverage:
                shown = [r for r in coverage[cid] if r["declaration"] in principal.get(cid, ())] or coverage[cid]
                links = [f"[{r['declaration'].rsplit('.', 1)[-1]}](../{r['file']}#L{r['lines'][0]})" for r in shown]
                lines.append("Checked proofs include " + " · ".join(links) + ".")
            lines.append("")
    return "\n".join(lines)


def apply_outputs(outputs, write=False):
    for name, content in outputs.items():
        path = ROOT / name
        if write:
            path.write_text(content, encoding="utf-8", newline="\n")
        elif not path.is_file() or read(path) != content:
            raise ValueError(f"Stale proof documentation: {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log-dir", type=Path, default=ROOT / "verification",
                        help="directory containing axioms-and-kernel.log and lean-fixture.log")
    parser.add_argument("--write", action="store_true", help="write updated ledgers and the index")
    args = parser.parse_args()
    outputs = assemble(read(args.log_dir / "axioms-and-kernel.log"), read(args.log_dir / "lean-fixture.log"))
    apply_outputs(outputs, args.write)
    print("Proof ledger, dependency edges and complete contract index agree with the transcripts.")


if __name__ == "__main__":
    main()
