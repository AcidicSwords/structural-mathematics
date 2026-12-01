# Actual integral detector lattice

For integral square action matrices $A_a$ and output columns $B_j$, the state $x$ is a row and action $a$ sends it to $x A_a$. The module $D$ is the integral span of the columns of the chronological products $A_w B$. The constructor in `DetectorLattice` begins with the actual columns of $B$. Applying detector matrices in reverse chronological order yields exactly the source product column for each word and output index. The proof gives both inclusions, including the empty word.

Each source action restricts to $D$ because a further letter gives another tagged column. Mapping restricted words back along the inclusion gives the original orbit, so they span the entire restricted module. Pairing with a row state gives the required interpretation. Associativity of the dot product with matrix multiplication proves its intertwining law.

A local PID is Noetherian and $D$ is a torsion-free submodule of a finite free module. Mathlib consequently supplies finite generation and freeness. The checked CO.03 theorem then gives the strict intrinsic-rank horizon for the original matrix outputs, over every ideal and for all initial states. If the rank is zero, each source output column vanishes. The proof also applies to a complete DVR without requiring completeness for this statement.

`finiteColumns` takes explicit action and output lists. With coverage of both index types it enumerates exactly all output columns at words shorter than a given bound. This explicit hypothesis matters when interpreting a length bound as a finite search. [Source statement CO4.1–CO4.2](../../math/OBSERVATION.md) · [Lean declarations](../../formal/SpectralCertificates/DetectorLattice.lean)
