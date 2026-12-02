# Actual workspace census of the 900-qubit DQI decoder

**The proposed removal of q899 is invalid: it is registered input data.** The
canonical public KMX declares it at physical line 904 as bit 6 of syndrome
register `S69`. Every wire from q840 through q899 is a registered input wire.
The 60 scratch wires are scattered among lower IDs, with q837 the highest.

A complete streaming census of the actual **132,100,188-line**, 2,872,030,405-byte
native source also found **no scratch wire used exclusively as a literal
compute-product / fanout / HMR temporary**. All 60 participate in additional data,
phase, or swap operations. No circuit rewrite was performed, and no width or cost
improvement is claimed. [Complete source-bound receipt](wire_lifetime_audit.json)

## Concrete source evidence

The census binds the canonical stream to SHA-256
`5175e9e3c4cf47de85306d65e72614f32b37edab768685bd0af57250bbff82f2`.
It records every operand role, first and last use, and the first instruction
outside the literal product-temporary roles for both the highest 60 IDs and the
actual 60 scratch wires.

| Wire | Actual status | First executable use | Other complete-circuit uses |
| --- | --- | --- | --- |
| q899 | Registered `S69[6]` | Line 82,309,295: `CX q898 q899` | 27,067 mentions; includes CCX controls and targets, swaps, HMR, reset, and phases |
| q837 | Highest scratch ID | Line 82,312,265: `CX q5 q837` | 26,851 CX-target uses, 893 CCX-control uses, 218 CCX-target uses, 55 HMRs, and phase/swap uses |
| q429 | Scratch | Line 82,354,555: `R q429` | 24,571 CX-target uses, 409 CCX-control uses, 289 CCX-target uses, 122 HMRs, and phase/swap uses |

The q837 example is particularly direct: its lifetime begins by accumulating an
affine value and later uses that value as a nonlinear control. Treating the wire
as a private zero-initialized product at every occurrence would change the actual
dataflow.

## The useful identity and its exact restriction

For disjoint control bits \(a,b\), target word \(z\), and a nonzero binary vector
\(v\), the map

\[
z\longmapsto z+vab
\]

can be implemented with one CCX and no private scratch. Choose any pivot
\(p\) in the support of \(v\), apply CNOTs from \(z_p\) to the other supported
target coordinates, apply \(\operatorname{CCX}(a,b;z_p)\), and reverse those
CNOTs. The two copies of each original \(z_p\) cancel; every supported target
receives \(ab\). This works for arbitrary initial target values.

This identity already appears in the recovered 897-qubit upstream source as
`exp/noscratch/kernels.py::rankone_xor`; it is not a new result from this census.
Transferring it into the 900-qubit program requires locating the actual input and
target coordinates and proving the local instrument contract, including every
guard and measurement-dependent correction. A source-level scratch allocation
does not establish that a current native wire has the same role after the
compiler's coordinate changes and lifetime reuse.

The necessary literal screen here allows a candidate scratch wire to occur only
as a CCX target, CX control, or HMR value. Even passing that screen would not
authorize a rewrite: the compute/fanout/repair pairing, entry-zero condition,
control stability, guard scope, and deadness of any removed classical record
would still need verification. Every candidate fails before those additional
checks become relevant. No live classical output or measurement repair was
removed.

This excludes deleting a whole current physical wire using only that literal
macro. It is **not a lower bound on circuit width**. A different basis, multiple
different rewrites covering a wire's various lifetimes, or a different decoder
could still reduce workspace. The ledger exposes the real lifetimes such a
construction must cover.

## Reproduction

Run from the repository root:

```sh
python competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/width/audit_wire_lifetimes.py \
  "$PUBLIC_900_CANONICAL_KMX"
```

The Python [driver](audit_wire_lifetimes.py) verifies the entire input digest
before and after the census, independently parses the header registers, and
checks their agreement with the C++ [streaming ledger](wire_ledger.cc). The
ledger reads to EOF and retains all quantum-operand roles rather than sampling
occurrences. The report contains the actual disqualification instruction for
each of the 60 scratch wires and does not create a candidate KMB.
