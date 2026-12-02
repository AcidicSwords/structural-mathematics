"""Materialize the measured fixed-H1 refit on the published chemistry loaders."""
import argparse
import hashlib
import io
from pathlib import Path
from zipfile import ZipFile, ZipInfo


HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "structure_transport" / "outputs" / "chemistry_candidate.zip"
SOURCE_LOADERS = "8971f375307299ec95b106dc3484cb75bde39b1f3df29c02614b35c3f5362509"
SOURCE_PARAMETERS = "33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec"
RESULT_PARAMETERS = "5dcc040397c2f2645232591147081eb4732fd75692a41d23455da20f71a9df43"


def build(component: Path, destination: Path) -> None:
    with ZipFile(component) as archive:
        raw = archive.read("dfthcsos/submission.npz")
        if hashlib.sha256(raw).hexdigest() != SOURCE_PARAMETERS:
            raise ValueError("Input parameters differ from the measured December 2 factorization")
        angle_files = {f"angle_k_{i}.kmb": archive.read(f"dfthcsos/angle_k_{i}.kmb")
                       for i in range(15)}
    digest = hashlib.sha256()
    for data in angle_files.values():
        digest.update(len(data).to_bytes(8, "big"))
        digest.update(data)
    if digest.hexdigest() != SOURCE_LOADERS:
        raise ValueError("The 15 ANGLE loaders differ from the measured competition component")
    payload = io.BytesIO()
    with (ZipFile(io.BytesIO(raw)) as original,
          ZipFile(HERE / "weight_update.npz") as update,
          ZipFile(payload, "w") as rebuilt):
        for name in original.namelist():
            data = (update if name in {"W.npy", "H2_I.npy"} else original).read(name)
            # Match the organizer Linux NumPy archive byte-for-byte on Windows too.
            info = ZipInfo(name)
            info.create_system = 3
            with rebuilt.open(info, "w", force_zip64=True) as entry:
                entry.write(data)
    parameter_bytes = payload.getvalue()
    if hashlib.sha256(parameter_bytes).hexdigest() != RESULT_PARAMETERS:
        raise ValueError("The rebuilt parameter archive differs from the measured candidate")
    destination.mkdir(parents=True, exist_ok=False)
    for name, data in angle_files.items():
        (destination / name).write_bytes(data)
    (destination / "submission.npz").write_bytes(parameter_bytes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="New dfthcsos component directory")
    parser.add_argument("--component", type=Path, default=BASE)
    args = parser.parse_args()
    build(args.component, args.destination)
