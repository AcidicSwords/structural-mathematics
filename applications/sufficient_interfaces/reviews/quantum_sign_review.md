# Independent review of the exceptional quantum macro

I reproduced the pinned-source run of **check_priced_receivers.py** at commit **25f1e77b3a1ba2b40e1db8184029dc70ef9dcba4**. It checked 970,496 active cube and tape assignments over 48 local macros. The extra quartic test accepts 280 of 651 transverse planes and rejects the exceptional source. The remaining 19 intervals are outside the accepted scope.

I separately read zero-based lines 12287 through 12333 of the KMX. At active guard b362 and clean entry q42=0, write \(a,b,c,d,e,h,i\) for q17, q18, q21, q28, q32, q36, q41. Let \(p=(a+i)(b+e)\) over \(\mathbb F_2\). Modulo quadratic phases the literal operations give
\[
 p(b+d)+(b+d)(h+d)(e+d)+(b+d)(h+b+e+i+p)(c+e+i).
\]
The outcome bit multiplies \(p\) twice, so its sign contribution cancels. In the coordinates
\((d+e,c+e+i,b+d,a+b+c,a,b,h)\)
I checked the 128 input patterns by direct subcube sums independent of the package's Möbius transform. The quartic is \(y_0y_1y_2y_3\), and the three transverse quadratic coefficients are \(y_1y_2,y_0y_2,(y_0+y_1)y_2\). Their span has dimension two and every wedge pairing vanishes.

With a fixed raw tape, the only first useful nonlinear wire from one CCX is a product \(P=AB\) of affine forms. A second paid gate can contribute a product of three affine combinations of the input and \(P\) to phase, together with \(P\) times an affine term and a quadratic. This includes a second CCX followed by free quadratic phase readouts. An invertible row operation on the three factors collects all copies of \(P\) into one factor, up to degree-two polynomials in those factors. Their additional contributions have the allowed \(P\)-times-affine or quadratic form. The resulting quartic requires complementary products \(AB,CD\) on the carrier. A two-dimensional transverse span must then contain a pair of nonzero wedge. The pinned source violates this condition. Three paid gates in the actual block attain the lower bound.

A separate lexical liveness check examined 60 block and written-bit incidences. All 65 intermediate reads before the archived unconditional overwrite or end are dominated by a fresh HMR inside the same active guard or an ancestor. In this block b185 is untouched before the unconditional HMR at index 14693.

**Scope.** This is a full local cube sign-phase result under the given clean-entry promises, fixed raw outcome tapes and affine auxiliaries. The exceptional block lies beyond the 26 matched prefix tables. Its archived reachable-input count is unspecified. The argument supplies no global cost lower bound with correlated outside wires, a smaller reachable domain, arbitrary unpriced phase rotations, approximation or a changed circuit boundary. The Lean path-cost lemmas do not formalize the quantum obstruction.
