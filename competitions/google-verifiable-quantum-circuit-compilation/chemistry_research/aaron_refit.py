"""Rebuild the measured chemistry component from Aaron Flouro's Apache-2.0 release."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import zipfile

import numpy as np

from v4_refit import materialize


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_parameters(path, params):
    # The measured Windows NPZ uses ZIP host ID 0. Pinning it makes its digest
    # portable across the native fitter and the Linux organizer container.
    with zipfile.ZipFile(path, "x", compression=zipfile.ZIP_DEFLATED) as archive:
        for name, values in params.items():
            member = zipfile.ZipInfo(name + ".npy")
            member.create_system = 0
            member.compress_type = zipfile.ZIP_DEFLATED
            with archive.open(member, "w", force_zip64=True) as handle:
                np.lib.format.write_array(handle, values, allow_pickle=False)


def build(source, destination, organizer):
    here = Path(__file__).resolve().parent
    results = json.loads(here.joinpath("aaron_experiments.json").read_text())
    original = (source / "submission.npz").read_bytes()
    patch = (here / "aaron_refit.npz").read_bytes()
    expected = results["exact_build"]
    if digest(original) != results["public_release"]["parameters_sha256"]:
        raise ValueError("Expected the pinned Aaron Flouro chemistry parameter file.")
    if digest(patch) != expected["parameter_patch_sha256"]:
        raise ValueError("The chemistry update differs from the measured patch.")
    if destination.exists():
        raise FileExistsError(destination)
    with np.load(io.BytesIO(original), allow_pickle=False) as archive:
        params = dict(archive)
    with np.load(io.BytesIO(patch), allow_pickle=False) as changed:
        materialize(params, changed)
    for name, fingerprint in expected["patched_arrays_sha256"].items():
        if digest(params[name].tobytes()) != fingerprint:
            raise ValueError(f"Unexpected reconstructed {name} values.")
    sys.path[:0] = [str(organizer / "kickmix"), str(here.parent / "structure_transport" / "chemistry")]
    import kickmix
    from cancel_commuting_xor import canonical_bytes, optimize, verify_witness
    from resynthesize_affine_blocks import resynthesize

    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
        component = Path(temporary) / "dfthcsos"
        component.mkdir()
        write_parameters(component / "submission.npz", params)
        if digest((component / "submission.npz").read_bytes()) != expected["output_npz_sha256"]:
            raise ValueError("The compressed parameters differ from the verified component.")
        for row in results["loaders"]:
            filename = f"angle_k_{row['batch']}.kmb"
            raw = (source / filename).read_bytes()
            if digest(raw) != row["source_sha256"]:
                raise ValueError(f"Unexpected public loader {filename}.")
            original_text = canonical_bytes(raw)
            first, witness = optimize(original_text)
            verify_witness(original_text, first, witness)
            improved, _ = resynthesize(first, 6)
            final, witness = optimize(improved)
            verify_witness(improved, final, witness)
            circuit = kickmix.Circuit.from_file(io.BytesIO(final.encode()), "kmx")
            with (component / filename).open("wb") as stream:
                circuit.to_file(stream, format="kmb")
            if digest((component / filename).read_bytes()) != row["output_sha256"]:
                raise ValueError(f"The reconstructed {filename} differs from the verified binary.")
        component.rename(destination)
    return {"output": str(destination), "parameter_sha256": digest((destination / "submission.npz").read_bytes()),
            "reconstructed_loaders": len(results["loaders"])}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path, help="Organizer dataset containing kickmix")
    parser.add_argument("source", type=Path, help="Public dfthcsos directory with parameters and 15 KMBs")
    parser.add_argument("destination", type=Path, help="New component directory")
    args = parser.parse_args()
    print(json.dumps(build(args.source.resolve(), args.destination.resolve(), args.data.resolve()), indent=2))
