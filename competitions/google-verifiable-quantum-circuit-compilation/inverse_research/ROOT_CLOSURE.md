# Seven ANDs are necessary and sufficient for the four-digit inverse root stage

The four-digit inverse stage in the public square-root study has Boolean multiplicative complexity **exactly seven** on its 192 legal inputs. XOR, constants, and reuse of wires are free in this model. The public study supplied a seven-AND formula and left the six-AND feasibility test undecided. A closed subspace of truth tables excludes six. Eighteen of the legal rows already force the exclusion. At the nine-digit interface, a separate degree argument raises the forward lower bound from 20 to **21**. [Public stage definition and prior results, §§6–9](https://www.kaggle.com/code/manwithacat/vqcc-invsqrt-the-square-root-stage-opened-up) · [Checked calculations](root_span.json)

## Which intermediate can the next gate use?

Let Ω be the set of promised input rows. Represent a Boolean wire by its entire column in the vector space of functions Ω → GF(2). XOR is addition, AND is pointwise multiplication. Let A be the span of the constant and the input columns. Let T also include the requested output columns. Each AND adds at most one dimension to the span of the wire history, so at least r = dim(T) − dim(A) gates are needed.

For any trial space E containing T, start at A and adjoin x·y whenever x and y are available and their product lies in E. Close under addition at every step. Call the resulting space C(E). A sequence of independent additions supplies a program for each of its columns. Conversely every program whose columns lie in E stays in C(E), by induction on its gates. In particular the exact optimum is

$$\min_{E\supseteq T,\ C(E)=E}\bigl(\dim E-\dim A\bigr).$$

For the forward implication take E to be the span of an actual program's history. For the reverse implication emit one AND at each dimension increase in the closure. Constants and all other required columns are available by affine readout. This handles partial truth tables and multiple outputs. The enumeration of candidate spaces can be expensive. [Lean proof that reachability is membership in every closed space](RootClosure.lean)

At the dimension lower bound r there is only **one** possible history space, T itself. A proper subspace S containing A, closed under every product that lands in T, excludes r whenever it omits an output. This yields a checkable certificate without enumerating r-gate circuits. A witness E larger than T identifies the independent intermediate information that must survive along the way.

## Apply the test to the actual stage

Divide the normalized input by 16 and fix its four omitted low bits to zero. At four digits the upper word z ranges from 64 through 255. Put d = floor(√z) OR 1, v = (d − 9)/2, and δ = z − d². The observed eight-bit word stores δ modulo 64 below the two bits of v. The inverse recovers z. The four omitted raw low bits pass through and shift neither d nor this calculation. At nine digits the same reduction covers all 196,608 upper words, even with the organizer's raw input bound, by taking raw input 4z and normalized input 16z.

For the inverse at four digits, dim(A) = 9 and dim(T) = 15. Compute the three auxiliary columns below, where x₀,…,x₇ are bits of the encoded input and each pair of decimal masks selects XORs of the original and earlier columns. Bit zero selects x₀.

| New column | Left XOR mask | Right XOR mask |
|---|---:|---:|
| p₀ | 1 | 2 |
| p₁ | 6 | 256 |
| p₂ | 200 | 776 |

Let S be A extended by these three columns. On all 192 rows it has dimension 12 and lies in T. The checker enumerates every pair of distinct factors modulo the constant. Every product in T lies in S. Equal factors square to themselves, and complementing a factor changes the product by an element of S. Thus six gates would force all output columns into a 12-dimensional space even though they and A span 15 dimensions. On the 18-row certificate the corresponding dimensions are 9, 14 and 15. Its separate verifier solves a binary linear kernel problem for each first factor. For an upper bound, adjoining the single intermediate v₀·v₁ to T suffices. Seven explicit products with affine readouts recover every z; the code verifies every output bit on all 192 rows. This settles the value computation. Implementing a clean reversible return on a fixed wire layout imposes further requirements. [Independent program and finite checks](root_span.py)

## Keep all three legal top digits

Fixing the top digit before bounding Boolean degree discards cross-digit constraints. With its two bits a,b, legal top digits satisfy ab = 1 + a + b. Reducing square-free monomials by this equation never increases degree. For a fixed low word the unique representative affine in a,b has its missing 00 value equal to the XOR of the three legal values. Thus interpolation followed by the ordinary Boolean Möbius transform computes the exact degree filtration on the promised domain.

After the first D−1 ANDs every available value has degree at most D. To see this, replace each product by a fresh symbol and expand the symbols in reverse chronological order. Each substitution increases the degree of a square-free monomial by at most one. If the output vectors modulo degree ≤ D have rank r>0, at least D−1+r ANDs are necessary. For nine digits, D=14 gives rank eight, hence **21**. The public inverse bound of 20 then gives **41** for a pair with the specified two stage interfaces, against an 88-gate construction. Different intermediate interfaces require a new bound. Run `python root_span.py` with NumPy to reproduce the complete rank table and both inverse certificates. [Square-root study](https://www.kaggle.com/code/manwithacat/vqcc-invsqrt-the-square-root-stage-opened-up) · [Boolean polynomial and inverse certificates](root_span.json)
