# The native locator of the 900-qubit decoder

The public decoder checks 4,026 roots of a single monic degree-35 polynomial over GF(4096). Its 35 nonleading field coefficients are affine functions of 420 physical quantum wires immediately after canonical KMX line 99,790,899. The field basis, each scanned organizer position, the affine source-to-coefficient map and the comparator scalings are available as numeric arrays. [Native binding](native_locator_binding.npz) · [Reconstruction receipt](native_locator_verification.json) · [Public decoder](https://www.kaggle.com/datasets/konradbhopenottaken/qcc-light-mu-selector-dqi)

The earlier numerator and its relationship to the protected phase are described in [the pre-division interface](NATIVE_NUMERATOR.md).

## Reading a comparator

Write the 12 captured little-endian bits of cell \(i\) as \(v_i(q)=A_iq+c_i\). There is an exact identity

\[
D(t_i)=u_i\bigl(v_i(q)+h_i\bigr)
\]

for all formal assignments of the 900 wires. The 4,025 ordinary cells flip the first two bits before the captured CCX and ten later, giving \(h_i=3\). The first cell flips all twelve beforehand, giving \(h_0=4095\). Its root and phase use the same monic polynomial as the other cells. The reconstruction checks every affine constant, all 3,623,400 field entries of the source directions and all 140,910 entries of the systematic evaluation matrix. This proof begins with the 4,026 comparator snapshots in the receipt's SHA-pinned input. [Reconstruction](native_locator.py)

The common 12-by-12 binary actions on all comparator covectors obey 132 independent constraints on 144 entries. The twelve-dimensional solution space has a primitive element with row-packed matrix 0x801c006003001800c106103101800d006002. The two nontrivial elements of GF(4) are also identified. Ratios of systematic Lagrange rows recover 4,026 distinct points on a projective line of size 4,097. Sending two omitted points to zero and infinity gives a chart \(z\) in which the affine comparator coset has one simple pole, at 2412. The change \(t=1/(z+2412)\) and normalization by 1044 give the monic polynomial. Every point passes with this normalization. [Field-action solver](native_field_action.py)

For the organizer's polynomial-basis field with modulus 0x1053, let \(\phi\) send the recovered primitive element to 3885. The physical point associated with \(t\) is \(\beta=1848\phi(t)+3686\). The organizer polynomial is

\[
D_{\rm host}(\beta)=1848^{35}(\phi D)\bigl((\beta+3686)/1848\bigr).
\]

The stored position is the integer \(j\) satisfying \(\beta=2^j\) in the organizer field. Six batches of 256 shots from the organizer's sampling procedure, drawn from one stream initialized at seed 67341260, reproduced 107,520 syndrome words. The 6,183,936 predicted site indicators matched the sampled support exactly, including 46,686 occupied sites. Across all 4,095 positions the sample contained 47,513 occupied sites. The other 827 occurred among the 69 unscanned positions. The replay used the named syndrome registers, a common classical mask and fixed zero HMR outcomes. [Field transport](native_physical_field.py) · [Physical check](check_native_physical_roots.py) · [Physical receipt](native_physical_roots_verification.json)

| Array | Meaning |
| --- | --- |
| physical_wire_coefficients, zero_input_coefficients | Native coefficients contributed by each of the 900 wire values and by the constant, in increasing degree |
| site_points, site_units, field_exponents | Cell evaluation points, nonzero scalings and primitive-element powers in the native field basis |
| host_wire_coefficients, host_zero_input_coefficients | Organizer-field coefficient directions and monic offset |
| host_positions, host_site_units, native_to_host | Organizer position for each site, comparator scalings and full field isomorphism |
| centered_first, centered_second, first_pair_lines | Two 12-bit comparator masks in the centered GF(4) frame and their canonical KMX line numbers |

## The two-bit projection

Multiplying the native locator value by \(t^{-17}\), then projecting with one binary functional and its GF(4) multiple, gives a quadratic rank of 3,771 on the 4,026 first-pair products. Thus 255 linear combinations of those products reduce to affine functions of the 420 coefficient bits. In the monic chart the returned basis vectors have support between 1,814 and 1,970 sites. The literal first comparator pair has rank 3,899 and 127 such relations. Converting the extra relations into fewer executed gates requires a circuit that retains the contributing products and implements the affine correction. [Projection check](check_native_gf4.py) · [GF(4) receipt](native_gf4_verification.json)

## Pulling back through the parent

From the root entry back through 2,095,685 native lines, the full locator stays affine on every classical branch. Immediately before CCX q693 q863 q316 at line 97,695,214 its coefficients require quadratic terms. Propagation of the exact Boolean algebraic normal form reaches the earlier cut immediately after line 97,639,206. At that cut the quadratic part contains 2,448 pairs, the complete bipartite graph between twelve common wires and 204 data wires. The 56,008 lines between these boundaries contain 912 unconditional CCX gates and 96 HMR operations. [Backward trace](trace_native_locator.py) · [Boundary receipt](native_backward_locator_verification.json)

## Reproduction

Use Python with NumPy. The extractor scans the public native KMX directly. It regenerates the 4,026-cell comparator covectors with SHA-256 2f5dbb015024cb8a54c2e5678c40d6276ccadeee64efc0fd2ca8786abc9d3eb8. The physical check uses the organizer's Kickmix runtime and the canonical text export of public DQI file 3fb3bafb43fe. The final command exports the full quadratic coefficient map at the earlier native cut.

~~~sh
python extract_locator_forms.py public-900.kmx root-scan-forms.json
python native_locator.py root-scan-forms.json rebuilt.npz --receipt locator.json
python check_native_physical_roots.py rebuilt.npz --parent-kmx public-900.kmx --receipt roots.json
python check_native_gf4.py root-scan-forms.json rebuilt.npz --receipt gf4.json
python trace_native_locator.py public-900.kmx rebuilt.npz --quadratic-map quadratic.npz --receipt trace.json
~~~
