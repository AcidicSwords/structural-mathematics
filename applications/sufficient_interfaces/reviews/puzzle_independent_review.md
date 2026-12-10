# Independent review of puzzle interface extension

Reviewed `PUZZLE_INTERFACE_EXTENSIONS.md`, `puzzle_interfaces.py`, and `check_puzzle_interfaces.py`. Ran the exact checker independently: **382 checks passed**, including the 101-vertex triangle fan and the same-source K5 regrouping. The checks are symbolic/rational and do not rely on numerical SDP or eigenvalue tolerances.

## PSD and arithmetic certificate

The source identity

\[
\operatorname{Diag}\mu-L/4=F^T\operatorname{Diag}(w)F,
\qquad w\ge0,
\]

implies \(U-\operatorname{Cut}(\sigma)=\sum_jw_j(F_j\sigma)^2\). Because signs are all one modulo two, each integer row has the claimed parity floor. The verifier reconstructs \(L\) from the original edge list, compares the full rational Gram identity, and accepts optimality only when a literal sign witness attains the proved bound. This is sufficient without solving an SDP. The rational-row/content normalization correctly preserves the squared scale before taking parity. The rejected altered-row certificate exercises actual source binding.

The kernel-face enumeration is also valid: selecting independent rows of a rational kernel basis determines its coordinate vector from those entries, and testing all \(2^r\) sign choices exhausts the possible sign vectors in that kernel. The documented corank cost is conditional on acquiring the PSD/source certificate and exact kernel. It does not solve sign completion for an arbitrary instance at polynomial cost.

## Triangle fans and shared-source regrouping

For \(k\) triangles sharing one vertex, the factors give \(U=9k/4\) and the parity floor \(k/4\). The displayed sign assignment cuts exactly \(2k\) edges. A common planar vector construction simultaneously attains all triangle SDP optima, so the relaxation gap \(k/4\) is genuine. At \(k=5\), the scalar integral rounding of \(45/4\) gives only 11, while the rowwise parity certificate proves 10. The \(k=50\) example is verified without enumerating its \(2^{101}\) states.

For all ten triples on five vertices, every edge occurs three times, so the source is exactly the complete graph K5 with edge weight three. The ten separate row floors give 20; the actual balanced cut has value 18. Regrouping as one five-clique gives \(U=75/4\), floor \(3/4\), and exact bound 18. The checker verifies equality of source Laplacians before comparing the two factorizations. The identity \(F^TF=3I+3J\) explains precisely which shared-row information the independent bounds omitted.

## Gaussian and crossing calculations

The exterior multiplication convention and the independent recursive Pfaffian agree in the inspected full-boundary checks. For

\[
f=c+\sum p_{ij}\theta_i\theta_j+t\theta_{1234},
\]

with even parity and \(c\ne0\), the residual \(\Delta=ct-\operatorname{Pf}(P)\) and decomposition
\(f=c\mathcal E(P/c)+(\Delta/c)\theta_{1234}\) are exact. The ordinary crossing has \(p_{13}=p_{24}=1\), \(t=1\), so \(\operatorname{Pf}(P)=-1\) and \(\Delta=2\). Changing its top coefficient to -1 gives the fermionic Gaussian crossing. No sign error found.

The skew Schur complement is \(A+BD^{-1}B^T\), with the stated scalar \(\operatorname{Pf}(D)\). The code compares all boundary coefficients, not merely the final total Pfaffian. Singular interior charts and zero-constant/odd local signatures are separately scoped, not silently treated as Gaussian.

## Bounded-defect expansion hypotheses

The \(2^{k'}\) expansion is valid under the stated planar, consistently ordered matchgate composition contract. A four-variable top monomial is an admissible pinned matchgate signature in a different chart; each term in the multilinear expansion therefore remains a planar matchgate network. Scalars and ordering signs must remain attached. The result does not cover arbitrary routing without charging crossings as defects or using a separate bounded-genus theorem, and it does not certify an unbounded-arity black-box signature from a few low-degree coefficients. Those limitations are correctly stated.

The implemented recursive Pfaffian is a small exact reference routine, not the asserted polynomial elimination algorithm. The prose's conservative polynomial arithmetic cost refers to available Pfaffian elimination for admitted networks; the code does not falsely label its reference recursion polynomial.

## Minor boundary clarification sent to author

The local Hadamard equality-tensor formula should either be stated for degree \(d\ge1\), with isolated original spins contributing a separate factor two, or define its degree-zero spin-summed tensor to have value two. Conventional zero-arity equality can instead be assigned value one. The global even-subgraph identity already has the correct isolated-vertex factor, and no executed result is affected.

No substantive error found in the reviewed certificate, examples, or stated bounded-defect theorem. Their general usefulness depends on source acquisition of a small defect set or a sharp arithmetic/PSD factor, which remains an explicit cost obligation.
