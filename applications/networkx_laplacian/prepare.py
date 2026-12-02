"""Fetch a pinned real workload and apply the locally reviewed NetworkX patch.

No issue, comment, pull request, or other upstream write is performed.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import time
import urllib.request
import zipfile


HERE = Path(__file__).resolve().parent
DEFAULT_WORKSPACE = Path(tempfile.gettempdir()) / "structural-networkx-laplacian"


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git(source: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(source), *args])


def prepare(workspace: Path) -> dict:
    provenance = json.loads((HERE / "provenance.json").read_text())
    upstream = provenance["networkx"]
    dataset = provenance["netscience"]
    workspace = workspace.resolve()
    source = workspace / "networkx"
    data = workspace / "networkx-laplacian-data"
    workspace.mkdir(parents=True, exist_ok=True)
    data.mkdir(exist_ok=True)
    started = time.perf_counter()
    cloned = not source.exists()
    if cloned:
        subprocess.run(["git", "init", "--quiet", str(source)], check=True)
        # The recorded source digests refer to Git's bytes on every platform.
        git(source, "config", "--local", "core.autocrlf", "false")
        subprocess.run(
            ["git", "-C", str(source), "fetch", "--depth=1", upstream["repository"], upstream["commit"]],
            check=True,
        )
        subprocess.run(["git", "-C", str(source), "checkout", "--detach", "FETCH_HEAD"], check=True)
    if git(source, "rev-parse", "HEAD").decode().strip() != upstream["commit"]:
        raise RuntimeError(f"Expected pinned NetworkX commit in {source}; refusing to change an existing checkout")
    original = git(source, "show", f'{upstream["commit"]}:{upstream["path"]}')
    if sha256(original) != upstream["original_sha256"]:
        raise RuntimeError("Pinned source content does not match its recorded digest")
    (data / "laplacian.original.py").write_bytes(original)
    bindings = [upstream, *upstream["companion_files"]]
    current_digests = [sha256((source / item["path"]).read_bytes()) for item in bindings]
    patch = HERE / "networkx-laplacian.patch"
    if sha256(patch.read_bytes()) != upstream["patch_sha256"]:
        raise RuntimeError("Patch digest mismatch")
    if current_digests == [item["original_sha256"] for item in bindings]:
        subprocess.run(["git", "-C", str(source), "apply", "--check", str(patch)], check=True)
        subprocess.run(["git", "-C", str(source), "apply", str(patch)], check=True)
    elif current_digests != [item["patched_sha256"] for item in bindings]:
        raise RuntimeError("Existing source/tests differ from recorded versions; refusing to overwrite them")
    for item in bindings:
        if sha256((source / item["path"]).read_bytes()) != item["patched_sha256"]:
            raise RuntimeError(f'Applied source digest mismatch: {item["path"]}')
    source_seconds = time.perf_counter() - started

    archive_path = data / "netscience.zip"
    downloaded = not archive_path.exists()
    started = time.perf_counter()
    if downloaded:
        request = urllib.request.Request(dataset["download_url"], headers={"User-Agent": "structural-mathematics-reproduction/1"})
        with urllib.request.urlopen(request, timeout=60) as response:
            payload = response.read()
    else:
        payload = archive_path.read_bytes()
    if sha256(payload) != dataset["archive_sha256"]:
        raise RuntimeError("Downloaded dataset archive digest mismatch")
    if downloaded:
        archive_path.write_bytes(payload)
    with zipfile.ZipFile(io.BytesIO(payload)) as archive:
        matrix = archive.read(dataset["archive_member"])
    if sha256(matrix) != dataset["matrix_sha256"]:
        raise RuntimeError("Dataset matrix digest mismatch")
    (data / "netscience.mtx").write_bytes(matrix)
    result = {
        "workspace": str(workspace),
        "networkx_commit": upstream["commit"],
        "networkx_cloned": cloned,
        "source_prepare_seconds": source_seconds,
        "dataset_downloaded": downloaded,
        "dataset_prepare_seconds": time.perf_counter() - started,
        "dataset_sha256": dataset["matrix_sha256"],
        "source_and_dataset_verified": True,
    }
    (data / "preparation.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=DEFAULT_WORKSPACE)
    print(json.dumps(prepare(parser.parse_args().workspace), indent=2))
