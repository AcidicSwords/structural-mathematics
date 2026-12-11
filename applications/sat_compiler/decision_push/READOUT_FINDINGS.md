# The continuation grammar determines the lawful zero-only quotient

## Established result

The seven Lean modules in this directory establish 58 theorem endpoints. They
compile against the verified application source at commit
`41418a612b5f456bd7cdba8ee95c4930878acb09` (source SHA256
`7a45f18ec5754fd2c296fa1d1259512f44ab372aa0f05738eec21cf72252979f`).
Their transitive axiom audit contains only `propext`, `Classical.choice`, and
`Quot.sound`. The intentionally false support-only signed control is rejected
because Lean's `decide` proves `1 = 0` false. A second false control rejects
the omission of denominator invertibility by proving `0 != 0` false.

The useful discriminating question is:

> Which continuations may actually be attached to an acquired boundary?

The answer changes the exact quotient. Let a finite boundary state set be I,
let f,g : I → Q be boundary signatures, and write

    pairing(f,c) = sum_i f(i) c(i).

If f and g are nonnegative and every allowed continuation c is nonnegative,
then agreement on whether `pairing(f,c)` vanishes, for every such c, is
**equivalent to equality of supports**. Multiplicities may lawfully be forgotten.

If every signed rational continuation is allowed, then agreement on the same
zero/nonzero answer for every c is **equivalent to nonzero proportionality**:

    exists a != 0, forall i, g(i) = a f(i).

Zero is included as its own class. A shared known nonzero coordinate fixes the
scale, and then contextual zero equivalence is exact signature equality.

This is a finite linear-algebra classification proved directly, not a claimed
new theorem in abstract linear algebra. Its application here prevents an
incorrect change of continuation grammar inside the signed SAT representation.
It does not establish an unrestricted computational lower bound.

## Why the classification holds

For nonnegative f,c, each term f(i)c(i) is nonnegative. Their sum vanishes if
and only if every term vanishes, equivalently, for every i, f(i)=0 or c(i)=0.
Equal supports therefore suffice. Conversely the coordinate pin c=delta_i
reads exactly whether f(i) is zero, so all such zero answers determine support.
Both implications are `nonnegative_zero_iff_support`.

For signed tests, suppose f(j) != 0. The two-coordinate continuation

    c = f(j) delta_i - f(i) delta_j

annihilates f. If it also annihilates g for each i, then

    g(i) f(j) = g(j) f(i).

The coordinate pin at j also forces g(j) != 0. Hence
`g = (g(j)/f(j)) f`, with nonzero ratio. If f is zero, all coordinate pins force
g to be zero. Conversely multiplication by a nonzero common scalar preserves
exact zero. This proves `signed_zero_iff_projective` and
`sparse_tests_complete`. The theorem `minor_separator` explicitly supplies a
separator when a two-by-two minor is nonzero. `exists_sparse_separator` covers
all failures of nonzero proportionality.

The separator coefficients use actual signature values. The theorem does not
provide a cheap procedure for acquiring those values. A two-sparse vector is
not automatically a low-bit-length vector unless its two coefficients are.

## The sparse continuations have explicit matching implementations

A weighted path with boundary vertices 0,1 and internal vertices 2,3 has edges

    0--2 of weight a, 2--3 of weight b, 3--1 of weight 1.

Its full four-entry deletion signature is

    (false,false) -> a
    (false,true)  -> 0
    (true,false)  -> 0
    (true,true)   -> b.

`unary_signature_exact` evaluates the actual weighted pairing recurrence for
all four independently assigned physical boundary bits, with arbitrary rational
a and b, including zero coefficients. No division is used in this gadget.

For two desired n-bit boundary strings s,t, attach this weighted selector to an
EQ4 fanout chain. At coordinate i:

* If s(i)=t(i), close the unused copied selector pair by EQ2 and pin the external
  pair to that common value.
* If s(i)!=t(i), transport each of the two physical selector ports to its
  external counterpart by EQ2 when s(i)=false, and NEQ2 when s(i)=true.

All internal anchor and occurrence port bits are summed independently in
`selectorNetwork`. The proved identity is

    selectorNetwork(s,t,a,b)(x)
      = a * [x = paired(s)] + b * [x = paired(t)].

It holds on every physical boundary assignment, including unpaired inputs,
coincident s=t, a=b=0, and an empty boundary. The construction contains n EQ4
cells, one EQ2 chain end, one weighted unary cell, and two cells per boundary
coordinate: `3n+2` local cells. The arithmetic statement about that stated
structural budget is `selector_cell_budget`. A concrete graph allocator and
finite reference replay below also verify this count and a `12n+6` vertex
upper bound on its tested cases; the latter bound is not asserted as a separate
universal kernel theorem in these modules.

Thus the signed projective classification is already forced by a compact
selector family, rather than by exponentially dense arbitrary dual tables.
`selector_contexts_force_projective` states this consequence for every pair of
logical boundary signatures. Its hypotheses allow arbitrary rational selector
weights a,b. This is a stronger continuation grammar than unweighted CNF
completion. Do not claim that the theorem forces SAT decision to compute #SAT.

The formal selector is a full-port tensor network made from actual local
matching partition functions. The four-vertex primitive itself is an actual
graph. A universal theorem instantiating global graph allocation for this exact
nested selector contraction is a separate correspondence obligation. The
accompanying finite Python graph replay does not replace that obligation.

## A concrete source-derived distinction

Take actual two-variable Boolean programs with boundary variable x and hidden
variable y:

    F(x,y) = not y
    G(x,y) = x or y.

Each program has one clause and is evaluated through the existing open physical
matching-tensor construction. Sum over the hidden y. The resulting exact
profiles are

    f(false)=1, f(true)=1
    g(false)=1, g(true)=2.

`fixedHidden_profile` and `disjunction_profile` prove these equations. Both
profiles are positive everywhere, so `all_nonnegative_completions_agree` proves
that every nonnegative completion has the same zero/nonzero answer for them.
Their closed counts are 2 and 3, but their closed satisfiability answers agree.

The actual weighted-path completion with a=2,b=-1 gives

    pairing(f,(2,-1)) = 1
    pairing(g,(2,-1)) = 0.

This is `actual_signed_completion_separates`. It proves that identical support
is insufficient after permitting this signed continuation. The profile
multiplicities matter because that enlarged grammar permits exact cancellation.
The negative control tries to claim the first value is zero; it is rejected by
the kernel.

## A stronger restricted linear-interface result

The preceding repository's equality source has residuals

    residual_s(t) = [s=t]

across a fixed n-bit | n-bit cut, with an n-factor nonlinear description. Its
existing exact-value linear-interface lower bound required the numeric delta
answers. `equality_zero_only_dimension` strengthens the requirement to just
correct **zero/nonzero** linear answers. If states are encoded in a finite
K-vector space M and every suffix t has a K-linear readout that is nonzero
exactly on its matching prefix s=t, then

    2^n <= dim_K(M).

The proof normalizes each nonzero diagonal readout by its own inverse and
applies the already verified delta-independence theorem. It works over every
field and does not require equal nonzero magnitudes. General nonlinear or
symbolic encodings are not covered. In particular the existing compact
coordinatewise-equality product remains valid; the source is trivially
satisfiable. This is a discriminator for an interface contract, not P != NP.

## Exact modular arithmetic for actual allocated graphs

`MatchingModularArithmetic.lean` defines the same head-partner recurrence over
an arbitrary commutative semiring. It proves that this generic recurrence
agrees with the existing rational `SignedMatchingEscape.partition`; no previous
partition definition is silently replaced. Two general identities are proved
directly by induction through every partner choice:

    phi(Z_R(w,V)) = Z_S(phi composed with w,V)
    Z_R(c*w,V) = c^(floor(|V|/2)) Z_R(w,V).

The first uses an actual semiring homomorphism. The second needs neither an
even-vertex premise nor a nonzero scale; odd-order partitions are zero by the
same recurrence. No positivity is assumed.

Suppose each rational edge weight has denominator dividing d, and an integer
weight W has been supplied with cast(W)=d*w. Then the precise clearing law is

    Z_Z(W,V) = d^(floor(|V|/2)) N

whenever the rational graph partition is the natural count N. This first uses
the homomorphism from integers to rationals. A separate homomorphism from
integers to ZMod M proves that reducing W before recurrence evaluation equals
reducing its integer partition afterwards. **There is no asserted homomorphism
from all rationals to ZMod M.**

If gcd(d,M)=1, the factor d^(floor(|V|/2)) is a unit modulo M. Thus the modular
partition is zero exactly when M divides N. If additionally N<M, that is
exactly N=0. Composite moduli are permitted. These identities change the
coefficient ring; they do not reduce the number of recurrence states.

The common-denominator12 condition is constructive: `scaledInteger(q)` is the
integer numerator of12*q, and `scaledInteger_correct` proves its exactness
under `Integral12(q)`. That condition is proved for every EQ4 and OR dictionary
weight, for integer weights, and for sums. The noncoprime breaker uses the
single rational edge of weight1. Clearing by12 and reducing modulo12 kills it,
although its rational partition is1. Invertibility is essential.

`MatchingWordReadout.lean` combines these identities with the root's explicit
M(N)=12*2^(N+1)+1. For a rational graph already proved to equal `wordNetwork(w)`,
its cleared modular matching partition is nonzero exactly when w belongs to
CNFSAT. The graph-to-word correspondence remains an explicit premise at this
level.

`AllocatedModularReadout.lean` discharges the remaining easy graph and local
arithmetic premises for the actual allocated `Program` type. It proves that
every dictionary primitive has denominator dividing12 at **all Nat addresses**,
not just present local vertices. The property is preserved by the base
allocator and by wire addition. Consequently a program with unit wires has
globally valid cleared integer weights. Applying the graph agent's proved
`Program.compile_correct`, the final modular readout theorem needs only:

* the actual program's `UnitWires` hypothesis; and
* the explicitly stated source-to-program equality
  `p.tensor = wordNetwork(source)`.

Allocation, endpoint correspondence, and coefficient-ring transfer are thereby
derived. The universal constructor producing such a p from each source word,
its physical runtime, and a polynomial evaluator of the modular matching
partition are **not assumed to have been proved** by this theorem. The scalar
modulus has linear bit length, but the direct recurrence can remain exponential.

## Independent replay and exact scope

`selector_graph_reference.py` builds actual disjoint gadget blocks and wires
using the existing GraphBuilder. It checks distinct present wire endpoints,
port coverage, base-edge containment, and the stated cell count. It evaluates
61 physical boundary states across seven graph cases, including zero weights,
negative fractions, constant coordinates, negation coordinates, coincident
selector points, complete cancellation, and no external ports. Every exact
matching partition agrees with the proved two-point signature. The result is
`selector_graph_replay.json`. These are finite checks of Python-generated
graphs and do not claim a polynomial general matching evaluator or a kernel
proof of Python execution.

The decisive consequence for the research program is a choice, with hypotheses:
maintain a nonnegative logical continuation grammar, where exact support is
sufficient; or retain the projective signed signature under a signed grammar.
Neither theorem supplies a polynomial representation and elimination algorithm
for arbitrary source-induced supports. A compact symbolic support may still
exist or be exploitable even when an explicit linear interface is large.
The unrestricted zero-readout question remains open in this work.

## Literature status checked during this continuation

These finite quotient and diagonal-rank arguments are standard linear algebra;
no novelty claim is made. The relation between finite linear state models and
Hankel-rank minimality is discussed in Balle, Panangaden and Precup,
[A Canonical Form for Weighted Automata and Applications to Approximate
Minimization](https://arxiv.org/abs/1501.06841), 2015. The formal argument here
is direct and does not import that paper as an axiom.

Current primary sources were also checked to avoid repeating stale claims
about algebraic-complexity status:

* [Anthropic's VP/VNP source README](https://raw.githubusercontent.com/anthropics/formal-math/main/vp-vnp/README.md)
  states arithmetic circuit lower bounds and explicitly says they do not
  settle P versus NP. It documents its statement-checking and axiom-checking
  requirements and says no human mathematician had checked its proof.
* [OpenAI's source repository](https://github.com/openai/math) describes mixed
  formalization coverage and the manuscripts as research data.
* [Ran Raz, ECCC TR26-359](https://eccc.weizmann.ac.il/report/2026/359/), revised
  December 9, 2026, gives noncommutative arithmetic-circuit lower bounds using
  these recent techniques. Its model still restricts the permitted operations.

No theorem from those newer research artifacts is imported into the present
Lean continuation, and no algebraic circuit separation is silently converted
into an unrestricted deterministic Turing-machine lower bound.
