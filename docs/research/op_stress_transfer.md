# Lifted stress alphabets in fixed contexts

For a positive probe rank $k\le\min(a,b)$, an $a\times b$ integral
uncertainty block over a discrete valuation ring with finite residue field
has a universal alphabet of exactly $k\max(a,b)$ matrices. The complete
output sets under each $k$-row field probe agree with those of the full
integral matrix lattice. `optimal_lifted_alphabet` takes a basis of the
checked finite-field interpolation space and lifts the entries of each basis
matrix. Having proved that the resulting integral span reduces to the
original residue space, it applies the exact residue criterion. The field
tests in that criterion retain the required rank through both factors.
[OC.02 and OC.03](../../math/COMPRESSION.md) · [Lean proof](../../formal/SpectralCertificates/StressAlphabet.lean)

`reduce_universal` gives the reverse implication needed for sharpness. Lift
a requested residue probe and its entire target operator to integral entries,
use exact probe equivalence over the field, and reduce the resulting single
source witness. `generator_lower` then applies the finite-field dimension
bound to the reduction of any competing integral family. In particular,
`rejects_larger_probe` proves that a family of optimal size for a smaller
positive width cannot realize all outputs of a larger allowed width. For
square matrices and a one-row consumer the optimal count is $d$, compared
with $d^2$ elementary directions for the full integral module.
[Interpolation and its lower bound](../../formal/SpectralCertificates/FiniteFieldProbes.lean) · [Integral lifting](../../formal/SpectralCertificates/ResidueLifting.lean)

## Source words and observations

An uncertainty source specifies parents $a$, nominal matrices $T_a$,
independent perturbations at eligible occurrences, integer strengths $M_a$,
and parent rate numerators $n_a$. A pointwise product chooses exactly one
whole matrix at each occurrence while leaving the requested parent word in
the same order. A nominal context can be a singleton choice set. `word_probe`
proves equality of the resulting complete shared-probe output sets for the
fixed word. `word_rank_trace` gives equality of the actual scalar image for
each field trace test of rank at most $k$. Taking sums of the word spans
over an allowed language preserves probe equivalence by `language_spans`.
These assertions allow arbitrary fixed intervening factors and correlated
rows within each chosen matrix.

For the normalized affine system choose nonzero field units $p,\pi$ with
$\pi^D=p$. The physical full letter uses
$\pi^{-n_a}(T_a+p^{M_a}Q)$ for integral $Q$. A finite actual variant uses
$\pi^{-n_a}T_a$ or that matrix plus the **whole** error
$\pi^{DM_a-n_a}G_j$. The field identity of these scalings holds for signed
strengths and rate numerators. `tagged_stress_minimum` first transports
the independent full affine choices to the compact span by probe congruence.
It then applies RS.01's attained-minimum theorem to the actual normalized
variant family. The resulting matrix belongs to the finite parent-word
family and its entry valuation attains the minimum for both families.
`optimal_tagged_stress` supplies the actual integral $kd$-generator witness
for every fixed word simultaneously.
[RS.01 switching theorem](../../formal/SpectralCertificates/Switching.lean) · [Parent normalization](../../formal/SpectralCertificates/TaggedSwitching.lean)

`tagged_word_bounds` covers arbitrary wordwise valuation thresholds on the
specified language. A finite length budget restricts the language. A fixed
normalized rate and intercept give a uniform entry-order threshold. Testing
each candidate rate and intercept this way preserves their feasible sets.
One row already observes every individual entry. Higher-rank joint trace
tests require the corresponding shared width, and the larger-probe
obstruction applies to these stronger consumers.

## Repeated-choice obstruction

Over the field of two elements let $L(z)$ have top row $(0,z)$ and bottom
row $(1-z,0)$. Every fixed square $L(z)^2$ is zero. The independently
selected product $L(1)L(0)$ is nonzero. The module checks that no single
fixed choice reproduces this switching product. The proof of the finite
affine minimum relies on independent occurrences. Computation times for
this alphabet and the analytic unrestricted-entry RS.04 criterion are
separate measurements.

