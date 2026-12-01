# The attained precision quotient

Fix a basis of the actual integral detector lattice. The linear map $h$ pairs a source row state with each basis column. Its range $L$ is the set of attainable codes. For every ideal $I$, the quotient carrier is $L/(L\cap I^r)$, where $I^r$ denotes the coordinatewise submodule with all $r$ coordinates in $I$. For precision $n$, take $I=(\pi)^n$.

The integral span of the basis and the integral span of all source-tagged words agree. Transferring ideal agreement across that equality proves both directions: two encoded quotient states coincide exactly when every protected future observation agrees modulo $I$. Every element of the quotient is attained by an actual initial state.

The reduced matrix is computed mathematically from the coefficients of the images of basis columns. It intertwines the source transition, preserves $L$, and preserves coordinatewise ideal membership. It therefore induces a linear action on the quotient. The output factors through this quotient and agrees with the original source output at every represented state.

Every sufficient representation of all admissible initial states admits a unique surjection from its attained states onto this quotient. A single prescribed initial state would instead require restricting to its reachable behavior. At precision zero or with an empty detector basis the quotient is a singleton. The cardinality formula for a specified Smith chart has its own proof obligation. [Universal Lean statements](../../formal/SpectralCertificates/PrecisionQuotient.lean) · [Mathematical source](../../math/OBSERVATION.md)
