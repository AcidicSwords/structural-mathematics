"""Minimal reader for Kickmix binary circuits (format version 2), standard library and NumPy only."""
import struct

import numpy as np

MAGIC = bytes.fromhex("d750c7d5c329d326e3cc9f6834f2b8bf")
HEADER = struct.Struct("<16sIIII" + "Q" * 9)


def read(path):
    """Return (num_qubits, registers, ops); ops are (type, qubits, bit, condition)."""
    data = open(path, "rb").read()
    head = HEADER.unpack_from(data, 0)
    if head[0] != MAGIC or head[1] != 2:
        raise ValueError(f"{path} is not a version-2 kmb file")
    num_qubits, num_ops = head[2], head[5]
    offset, registers, arrays = HEADER.size, [], {}
    while offset < len(data):
        kind, length = struct.unpack_from("<QQ", data, offset)
        payload = data[offset + 16:offset + 16 + length]
        offset += 16 + length
        if kind == 0:
            name_length, count = struct.unpack_from("<II", payload, 0)
            name = payload[8:8 + name_length].decode()
            ids = np.frombuffer(payload, dtype="<u4", count=count, offset=8 + name_length)
            registers.append((name, [int(i & 0x7FFFFFFF) for i in ids if i & 0x80000000]))
        elif kind == 1:
            arrays["types"] = np.frombuffer(payload, dtype=np.uint8)
        elif 2 <= kind <= 9:
            arrays[kind] = np.frombuffer(payload, dtype="<u4")
    types = arrays.get("types", np.zeros(0, np.uint8))
    if len(types) != num_ops:
        raise ValueError(f"{path}: operation count mismatch")
    cursor = {k: 0 for k in range(2, 10)}

    def take(k):
        value = int(arrays[k][cursor[k]])
        cursor[k] += 1
        return value

    ops = []
    for t in types.tolist():
        qubits = ()
        if (t & 0x30) == 0x30:
            qubits = (take(2), take(3), take(4))
        elif t & 0x20:
            qubits = (take(5), take(6))
        elif t & 0x10:
            qubits = (take(7),)
        bit = take(8) if t & 0x40 else None
        condition = take(9) if t & 0x80 else None
        if (t & 0x7F) == 0x13:
            raise ValueError("Z_POW is not allowed in ANGLE loaders")
        ops.append((t, qubits, bit, condition))
    return num_qubits, registers, ops
