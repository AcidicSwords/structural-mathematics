# Exact compiler input and certificates

The constructor takes finite rational matrices integral at a declared prime. A source describes row states, a finite ordered list of square actions, and a rectangular output matrix. The declared state dimension and number of outputs also give meaning to empty matrices. Precision is a nonnegative number of base-prime digits. The source and each exported matrix use nested row arrays.

An entry is a JSON integer or a reduced signed rational string such as `"-2/3"`. A rational denominator must exceed one and be coprime to the prime. Primality is tested by exact division. Malformed input, composite bases, and inadmissible assumptions return `refused`. A limit on arithmetic work or modulus size returns `unresolved`. A previously written output is replaced only after construction succeeds.

```sh
python tools/compile_observation.py --source examples/compiler/two_mode.json --output check-logs/two-mode.cert.json
python tools/compile_observation.py --source examples/compiler/shared_probe.json --output check-logs/rectangular.cert.json
python tests/verify_compiler_reference.py
```

## Acquisition and source binding

Begin with the columns of the actual output matrix $B$. At each step, select an integral basis from actual tagged columns by pivoting on a nonzero coefficient of least $p$-adic valuation. The pivot divides the remaining coefficients in the local ring. Solve exactly for seed and one-step coordinates. If an action adds an integral direction, extend the list with its tagged images and repeat. Field rank alone cannot decide this closure test. Prepending an action to a column tag preserves chronological source multiplication.

The certificate includes the complete input, rank, actual chronological tags, basis matrix $P$, source coordinate witnesses $PC=B$ and $A_aP=PR_a$, and a rectangular Smith certificate. Integral invertible matrices $U,V$ and both inverses satisfy $UPV=\operatorname{diag}(p^{s_i})$ with any additional rows zero. Hence an attained coordinate state $z=xP$ has Smith coordinates $zV$, with the $i$th component divisible by $p^{s_i}$. At precision $n$ this mode contributes $p^{\max(n-s_i,0)}$ attainable residues. Every component is reconstructed in the same source coordinate system.

The nilpotent example $A=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$, $B=(0,1)^T$ exposed a pivoting defect during development. SymPy 1.14.0 can return its input matrix when stacking a single column. A row swap then changed the column associated with the empty word. The constructor now pivots on a private copy. The regression checks the actual tagged columns $B=(0,1)^T$ and $AB=(1,0)^T$ and their Smith exponents $(0,0)$. [Constructor regression](../tests/verify_compiler_reference.py)

For the four-coordinate example, the actual tags are the empty word and action zero, its basis sends $(x,y,u,v)$ to $(x,x+4y)$, and the Smith exponents are 0 and 2. Integral subtraction recovers the chart $(x,4y)$ used by the earlier corpus proof. At three bits there are 16 attained states. [Worked mathematical example](../math/OBSERVATION.md)

## Rectangular uncertainty

An optional independent full integral uncertainty source specifies the matrix dimensions, the shared probe row count $k$, and one nominal matrix. The supported range is $1\leq k\leq\min(a,b)$. The constructor searches for a monic irreducible polynomial over the actual residue field and represents extension elements by their coefficients in increasing degree. It evaluates the linearized-polynomial coefficient basis, transposing the construction for tall matrices. The exported $k\max(a,b)$ generators use their ordinary integral lifts. The independently supplied nominal is common to both affine families. Dependent rows retain their joint linear constraints. A fixed repeated choice is outside the independent-choice input contract.

The Python constructor returns a candidate. The kernel gate and reduced executor consume certificates in subsequent stages. The machine-readable schema describes field and array structure. The parsers and proof checker enforce dimensions, canonical scalars and the mathematical identities. [Certificate schema](../schemas/observation_certificate.schema.json)
