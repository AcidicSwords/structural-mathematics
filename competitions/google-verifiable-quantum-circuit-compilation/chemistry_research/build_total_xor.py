"""Lift a streamed 5-word chemistry family to the total XOR oracle in Eq. (72)."""

import argparse
from pathlib import Path
import io
import shutil
import zipfile

import numpy as np

from compile_even_words import append_banked_correction
from native_product_rank import native_ops, pack, simulate
from total_xor_frame import compile_frame
from check_total_xor import prove


def build(archive, destination, banked=False, fold_z_phases=False, separable=False, joint_quadratic=False):
    import kickmix

    if joint_quadratic and (banked or separable):
        raise ValueError("Joint quadratic lowering applies to the frame compiler only")
    destination.mkdir(parents=True, exist_ok=False)
    with zipfile.ZipFile(archive) as bundle:
        with bundle.open("dfthcsos/submission.npz") as source:
            with (destination / "submission.npz").open("wb") as output:
                shutil.copyfileobj(source, output)
        with np.load(destination / "submission.npz", allow_pickle=False) as data:
            groups, atoms, _ = data["W"].shape
            addresses = np.arange(data["U"].shape[-1] + groups * atoms)
        previous = [0] * 35
        for k in range(15):
            member = bundle.read(f"dfthcsos/angle_k_{k}.kmb")
            native = kickmix.Circuit.from_file(io.BytesIO(member), "kmb")
            buf = io.BytesIO()
            native.to_file(buf, format="kmx")
            ops = native_ops(buf.getvalue())
            current, _, _ = simulate(ops, addresses, previous, 11, 128)
            columns = [a ^ b for a, b in zip(previous, current)]
            previous = current
            if not (banked or separable):
                code = (
                    buf.getvalue().decode()
                    if k == 0
                    else compile_frame(buf.getvalue(), fold_z_phases=fold_z_phases, joint_quadratic=joint_quadratic)
                )
                if not prove(code.encode(), addresses, columns):
                    raise ValueError(f"Full XOR identity failed for batch {k}")
                dest = destination / f"angle_k_{k}.kmb"
                if k == 0:
                    dest.write_bytes(member)
                else:
                    kickmix.Circuit(code).to_file(str(dest), format="kmb")
                continue
            # Change the output basis by CNOTs. Dependent truth columns disappear,
            # and the inverse CNOTs restore the original 35 public word coordinates.
            basis = []
            moves = []
            expected = columns.copy()
            signatures = columns.copy()
            if separable:
                for j, x in enumerate(columns):
                    bits = np.unpackbits(
                        np.frombuffer(
                            x.to_bytes((len(addresses) + 7) // 8, "little"), np.uint8
                        ),
                        bitorder="little",
                    )[: len(addresses)]
                    mixed = (
                        bits
                        ^ bits[addresses // 16 * 16]
                        ^ bits[addresses % 16]
                        ^ bits[0]
                    )
                    signatures[j] = pack(mixed)
            for dst in range(35):
                for pivot, src in basis:
                    if signatures[dst] >> pivot & 1:
                        signatures[dst] ^= signatures[src]
                        columns[dst] ^= columns[src]
                        moves.append(f"CX q{11 + src} q{11 + dst}")
                if signatures[dst]:
                    basis.append((signatures[dst].bit_length() - 1, dst))
            matrix = np.stack(
                [
                    np.unpackbits(
                        np.frombuffer(
                            x.to_bytes((len(addresses) + 7) // 8, "little"),
                            dtype=np.uint8,
                        ),
                        bitorder="little",
                    )[: len(addresses)]
                    for x in columns
                ],
                axis=1,
            )
            header = [
                line
                for line in buf.getvalue().decode().splitlines()
                if line.split()[0] in {"REGISTER", "APPEND_TO_REGISTER"}
            ]
            oracle = append_banked_correction(
                kickmix.Circuit("\n".join(header)), matrix, list(range(11, 46))
            )
            body = [
                line
                for line in str(oracle).splitlines()
                if line.split()[0] not in {"REGISTER", "APPEND_TO_REGISTER"}
            ]
            code = "\n".join(header + moves + body + moves[::-1])
            if not prove(code.encode(), addresses, expected):
                raise ValueError(f"Full XOR identity failed for banked batch {k}")
            result = kickmix.Circuit(code)
            result.to_file(str(destination / f"angle_k_{k}.kmb"), format="kmb")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("portfolio", type=Path)
    p.add_argument("component_directory", type=Path)
    p.add_argument(
        "--fold-z-phases",
        action="store_true",
        help="Apply missing low-address quadratic phases directly as conditional CZs",
    )
    p.add_argument(
        "--banked",
        action="store_true",
        help="Use the independent banked table compiler for comparison",
    )
    p.add_argument(
        "--banked-separable",
        action="store_true",
        help="Find every output parity that separates into a bank and column function",
    )
    p.add_argument("--joint-quadratic", action="store_true", help="Minimize simultaneous cache products exactly")
    args = p.parse_args()
    build(
        args.portfolio,
        args.component_directory,
        args.banked,
        args.fold_z_phases,
        args.banked_separable,
        args.joint_quadratic,
    )
