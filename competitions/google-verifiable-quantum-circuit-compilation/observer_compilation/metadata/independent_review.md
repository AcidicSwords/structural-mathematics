# Independent review of the streaming reaction-depth port

## Verdict and scope

**No remaining blocker** within the canonical-native-export contract below.

The reviewed port implements the same ordered state recurrence as the pinned
public Kickmix source, on its stated input domain: **canonical KMX exported by
the pinned native runtime, with the exported qubit and classical-bit allocation**.
The operation list is streamed instead of retained. This changes the memory
needed to compute metadata; it does not change the circuit or its metric.

This review is independent of the port author. It includes a case-by-case source
comparison, a serialization/ordering argument, and 16 hand-selected comparisons
with the recovered official binary. The native comparison is an executed finite
check, not a claim that an opaque binary has been formally proved equivalent to
the public source for every input. The port's separate verification receipt binds
the additional native comparisons and the complete candidate scan.

This is an implementation of an existing upstream recurrence and an already
reported streaming fix. It is **not a new quantum algorithm, a circuit-cost
reduction, or a new definition of reaction depth**. In particular, the metadata
calculation does not establish phase correctness. The full organizer simulation
and its source-bound result remain separate obligations.

## Source bindings

The primary source is Qualtran commit
`f559b12af459e7e97e6c6c382434431c03b903c9`:

- [The recurrence, circuit_util.cc](https://github.com/quantumlib/Qualtran/blob/f559b12af459e7e97e6c6c382434431c03b903c9/kickmix/src/kickmix/circuit/circuit_util.cc).
- [Circuit::reaction_depth and canonical serialization, circuit.cc](https://github.com/quantumlib/Qualtran/blob/f559b12af459e7e97e6c6c382434431c03b903c9/kickmix/src/kickmix/circuit/circuit.cc).
- [The compact-array iterator and argument roles, circuit.h](https://github.com/quantumlib/Qualtran/blob/f559b12af459e7e97e6c6c382434431c03b903c9/kickmix/src/kickmix/circuit/circuit.h).
- [Fixed-precision angle parsing and exact decimal serialization](https://github.com/quantumlib/Qualtran/blob/f559b12af459e7e97e6c6c382434431c03b903c9/kickmix/src/kickmix/util/fixed_precision_angle_128.cc).
- [Existing upstream memory report, issue 1993](https://github.com/quantumlib/Qualtran/issues/1993).

The recurrence was fetched independently through the GitHub connector and
compared with the retained snapshot. The final snapshot is byte-identical to the
pinned source; an extra transport-added blank line at EOF was removed before this
binding. The Git blob identifier of `circuit_util.cc` is
`256afad75334d9d31864aa4559d3543fb951fa2b`.

| Reviewed object | SHA-256 |
|---|---|
| `upstream/circuit_util.cc` | `7df1db52ad6e38db834b90dc3454079a803bc916b6e8024333328ddcff44e7d5` |
| `reaction_depth_stream.cc` | `530eb829b8471ba306ebbbbd1dfcf98bd1a8ffa2adef68825ee9da2189d4bb05` |
| Independently tested executable | `c802c6418acb524cd9bfb37a99119ab9b6474dfe45da7934cee6e695c2e77914` |
| Recovered official `kickmix.so` | `c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e` |
| Actual rebuilt seven-anchor candidate KMB | `aa5449df512d0577e1fe4e082655ed2ad73c33b60f5565c2424f0d13b557d89d` |
| Fresh canonical export of that candidate | `4f5499a873ca89704f6c37b2016ef8786f739e3d9bc04a13f61a27b56c0e0e85` |

The full candidate export contains 147,255,924 native operations, 900 qubits and
692,061 classical bits. It is the rebuilt candidate, not the earlier six-anchor
parent used by the Cartier observer experiments. The export identity is recorded
in `canonical_export.json`; the full scan result is in `full_stream_result.json`.

## Why streaming preserves the result

For fixed allocation, let the recurrence state be

\[
S=(x,z,c,K),\qquad
x,z\in\mathbb N^{n_q},\quad c\in\mathbb N^{n_b},
\]

where `K` is the condition-depth stack. Initially all arrays are zero and
`K = [0]`. For each operation `o`, let `F_o` denote the exact ordered reads,
maximum updates, assignments and stack operations in the source switch. The
upstream implementation first materializes

\[
(o_1,\ldots,o_m)=\operatorname{iter\_ops}(C)
\]

and then computes

\[
S_i=F_{o_i}(S_{i-1}),\quad i=1,\ldots,m.
\]

The port reads a canonical serialization of the same circuit. `REGISTER` and
`APPEND_TO_REGISTER` describe the allocation/register layout and do not occur as
native operations. Every remaining canonical operation line gives the same
kind, ordered qubit arguments, classical target, optional classical condition
and, where present, angle as `iter_ops`. `INFO_TAG` remains one no-effect native
operation. Native canonicalization expands register-valued debug targets before
export. Consequently, the port visits exactly the same ordered operation stream.

Induct on the number of consumed operations. The initial states agree. If the
states agree before operation `o_i`, then the guard depth is computed from the
same stack top and optional classical-bit depth. The reviewed branch performs
the same reads and writes in the same order, so the states agree afterwards.
Auxiliary line counters and operation counts never enter these writes. Therefore
the states agree after all `m` operations. Both implementations return the
maximum entry of the **final** `x`, `z` and `c` arrays, so the scalar results agree.

The integer implementation uses unsigned 64-bit depth values on the tested
64-bit host, matching the upstream `size_t` width. The candidate is far below
overflow: each operation increases any dependency depth by only a bounded
constant, and there are fewer than 148 million operations.

The recurrence state occupies `O(n_q + n_b + h)` words, where `h` is maximum
condition-stack height. The parser additionally stores one line and a fixed
finite set of instruction counters. It does not retain `O(m)` operation objects.
The canonical export is on disk; its disk space and export cost are not claimed
to disappear.

## Semantics checked explicitly

| Operation family | Required behavior and reviewed handling |
|---|---|
| Classical guards | The guard depth is the maximum of the current stack top and any per-operation condition-bit depth. No branch outcomes or input values are substituted. |
| `PUSH_CONDITION` | Push the depth at that instant. Mutating the condition bit later does not change the saved stack entry. |
| Conditional versus unconditional | Unconditional means both an empty extra condition stack and no per-operation guard. A conditional operation with guard depth zero is still conditional. |
| `CX` | X dependency propagates from control to target; Z dependency propagates from target to control. The two depths are kept separate. |
| `CZ` | Each wire's Z depth receives the opposite wire's X depth and the guard depth; X depths are unchanged. |
| `SWAP` | An unconditional swap exchanges each pair of depths. A conditional swap takes the source-specified maxima and adds the guard dependencies. |
| `CCX`, `CCZ` | Native `iter_ops` assigns the first printed control to `q_control2`, the second to `q_control1`, and the last wire to `q_target`. The final port preserves that ordered assignment literally. |
| `CSWAP` | The first printed qubit is the Fredkin control; the last two are swapped. The source snapshots `dx`, `dz`, `dxc` before writing. The port does the same. |
| `R` | An unconditional reset clears X and Z depths. A conditional reset only bumps X by the guard depth and retains Z, exactly as the public recurrence does. |
| `HMR` | An unconditional HMR overwrites the classical result depth with old Z depth plus one, then clears the qubit depths. A conditional HMR retains the source maxima, and bumps the qubit depths by the guard. |
| Classical stores | Unconditional `BIT_STORE0/1` clears that bit's dependency depth. Conditional stores retain its previous depth through a maximum. |
| `Z_POW` | Canonical angles have already been rounded by the native 128-bit parser. An angle is an integral number of half-turns exactly when every fractional decimal digit is zero. The port uses digits, not floating-point conversion. |
| Final reduction | The final array maximum is returned, not the maximum encountered during execution. Resetting qubits and overwriting classical bits can reduce the reported value. |

The angle precondition is substantive. For example, a tiny nonzero raw decimal
can round to native zero. The port is not advertised as a replacement parser for
that raw text: its input is the native export, which writes the rounded angle
exactly. Conversely, a canonical angle arbitrarily close to an integer must
still count as nonintegral when its fractional digits are nonzero.

One issue found during review was the printed-order versus native-role order of
the two CCX controls. Distinct-wire circuits gave the same result, but an aliased
control/target could expose update-order differences. The port was corrected to
the literal native order before the retained source and executable hashes above.

## Independent executed fixtures

All 16 cases below were constructed with the recovered official module under
Python 3.13, serialized with native `Circuit.to_file(..., format="kmx")`, and
compared with both native `reaction_depth()` and the compiled streaming port.
All three values, including the hand expectation, agreed. The executable hash is
bound above. These cases deliberately target semantic distinctions that ordinary
unconditional gate chains would miss.

The following is the complete fixture map; semicolons separate KMX lines.

| Case | Circuit | Expected and observed depth |
|---|---|---:|
| Final maximum can decrease | `CCZ q0 q1 q2; R q0; R q1; R q2` | 0 |
| HMR feedback | `CCZ q0 q1 q2; HMR q0 b0; Z q3 if b0` | 2 |
| Conditional reset preserves Z | `CCZ q0 q1 q2; R q0 if b0; HMR q0 b1` | 2 |
| Unconditional reset clears Z | `CCZ q0 q1 q2; R q0; HMR q0 b1` | 1 |
| Unconditional bit overwrite | `HMR q0 b0; BIT_STORE0 b0` | 0 |
| Conditional bit overwrite | `HMR q0 b0; BIT_STORE0 b0 if b1` | 1 |
| Frozen pushed condition | `PUSH_CONDITION if b0; HMR q0 b0; X q1; POP_CONDITION; BIT_STORE0 b0; R q0` | 0 |
| Zero-depth guard remains conditional | `CCZ q0 q1 q2; PUSH_CONDITION if b0; R q0; POP_CONDITION; HMR q0 b1` | 2 |
| Near-integer angle | `Z_POW q0 1.000000000000000000000000000000000001` | 1 |
| Tiny angle rounded before export | `Z_POW q0 0.000000000000000000000000000000000000000000001` | 0 |
| Integral angle | `Z_POW q0 1.0` | 0 |
| CNOT Z propagation backwards | `CCZ q0 q1 q2; CX q3 q0; HMR q3 b0` | 2 |
| CNOT Z does not propagate forwards | `CCZ q0 q1 q2; CX q0 q3; HMR q3 b0` | 1 |
| CNOT X propagation forwards | `CCX q0 q1 q2; CX q2 q3; CCX q3 q4 q5` | 2 |
| CSWAP first qubit is the control | `CCX q0 q1 q2; CSWAP q2 q3 q4; HMR q2 b0; R q0; R q1; R q3; R q4` | 2 |
| Empty-stack pop is a no-op | `POP_CONDITION` | 0 |

The last case also agrees with the source's guarded pop behavior. The actual DQI
candidate has a balanced stack, so its result does not depend on accepting an
unmatched pop. Unknown operations and out-of-allocation operands are rejected
by the port. Malformed or noncanonical inputs are outside the stated equivalence
contract and are not evidence about a valid candidate.
