# Exact frontier scope, an antichain family, and its lawful elimination

## Result

The implemented profile dominance relation does not have a universal polynomial width bound before preprocessing. There is a connected, linear-size source family with at least `2^m` incomparable terminal signatures. The same obstruction can occur in the actual occurrence cores produced by the retained arbitrary-CNF constructor, after padding elimination and twin collapse.

This is a limitation of this particular raw representation and dominance relation. Both variants below are easily satisfiable, and the current compiler's source-checked pure-literal preprocessor eliminates them completely. They do not establish a lower bound for SAT decision, for a different source reduction, for a stronger receiver, or for the compiler after its preprocessing. With the same acquired D and dominance relation, the terminal signature argument is independent of the order in which those pins are processed. The remaining cost obligation is a universal bound on acquisition and on the states and comparisons that survive the actual lawful preprocessing and composition, or a different exact readout with such a bound.

The finite review is in `frontier_review.py`, with current code and fixture hashes in `frontier_review_checks.json`. `frontier_antichain_fixture.json` contains actual clauses for both variants at `m=4`. No large antichain was acquired beyond `m=8`; no frontier at all was acquired for the translated-core signature check.

## 1. The relation being tested

At a prefix, a state records three source-derived sets:

- blocks already covered by selected pins;
- remaining pins forbidden by a selected pin;
- exterior atoms forbidden by a selected pin.

State A may be replaced by B when B covers every block covered by A, while B forbids no additional remaining pin or exterior atom. If a common next pin is selected, safety follows from the inclusion of the remaining-pin forbidden sets; taking unions with that pin's actual incidence masks preserves all three inclusions. If it is skipped, removing the processed pin from the future domain also preserves them. This is the step simulation used by the frontier.

Every candidate transition has a recorded map to a retained dominating state. The independent reader regenerates candidates from the source, checks the map on every candidate, and checks each retained source representative. Consequently each full safe pin assignment has a retained terminal state that dominates it. This is existence preservation and preservation of exterior goals; it is not a multiplicity-preserving operation.

The implementation compares candidate pairs and then searches retained dominators. If C_i is the number of distinct candidate states at layer i, its acquisition has a conservative bound `poly(N) * (1 + sum_i C_i^2)`, before matching readouts. Reading a supplied domination map avoids rediscovering the comparisons, but that cheaper reader does not erase the producer's work. State masks and count integers have polynomially bounded bit lengths; their bit operations must be included in the polynomial overhead.

## 2. A family on which pruning succeeds

The earlier complete-profile example has a path on pins `1,...,3m` and one block per consecutive triple, together with its private isolated exterior atom. It has exactly `2^m` safe terminal profiles, but the frontier avoids enumerating them.

After pins `1,...,3j`, the unique retained state covers exactly the completed j blocks and blocks no future pin or exterior atom. The first pin of the next triple creates two incomparable states: skip it, or cover the next block while blocking the following pin. After the second pin there is a state that covers the block without blocking a future pin; it dominates the alternatives. Skipping the third pin keeps that state and dominates selecting the third pin. Thus the successive retained widths are `2,1,1` for each triple.

For every m the implementation therefore has maximum width 2, total retained states `4m+1`, transitions `7m`, and recorded comparisons `18m−3`. The final matching succeeds in one call. The independent review checked the exact intermediate states, not only these totals, for `m=1,2,4,8,16,32,64`.

## 3. A raw source with incompatible signatures

For `0 <= i < m`, let

- `s_i=3i+1`, `t_i=3i+2`, `r_i=3i+3`;
- `z_i,q_i,p_i,u_i,w_i` be five private exterior atoms, numbered after the path.

Use the positive blocks

`(s_i,z_i)`, `(t_i,q_i)`, `(r_i,p_i)`, `(u_i,w_i)`.

Use all exclusions along the path `1,...,3m`, and the additional exclusion `s_i u_i` for each i. In signed CNF notation an exclusion `ab` is `(-a,-b)`.

This source has `8m` atoms, `8m−1` binary clauses, and `24m−3` symbols when a clause delimiter costs one symbol. Every atom has one positive owner. Its full clause-incidence graph is connected: the path connects all path vertices, and each other vertex is joined to that path by its positive block or by the edge through `u_i`.

The greedy induced-path acquisition deletes `(1,2,3)`, then `(4,5,6)`, and so on. Thus D is exactly the path, and every exterior atom is isolated after D is deleted.

For any pin set T, define its special signature `S(T)={i : s_i is selected}`. The following two identities hold directly in the source:

1. Positive block `(s_i,z_i)` is covered by T exactly when `i` is in `S(T)`.
2. Exterior atom `u_i` is forbidden by T exactly when `i` is in `S(T)`.

Suppose terminal state A can be replaced by B. The coverage inclusion gives `S(A) ⊆ S(B)`. The reverse forbidden-exterior inclusion gives `S(B) ⊆ S(A)`. Therefore their special signatures are equal.

Every subset S of the m specials is safe, since consecutive specials are distance three apart on the path. It also extends to a full source model: select exactly those special pins, select all exterior atoms except set `u_i=false` whenever `i` is selected, and set all other pins false. Every block and every exclusion then holds.

The checked simulation must retain a dominating terminal state for each of these `2^m` actual pin assignments. One terminal state cannot dominate two different signatures. Hence at least `2^m` terminal states are necessary for this particular frontier, despite the source size being linear in m.

### Measured small raw widths

The following are measured values, not an asserted closed formula for the exact width.

| m | Proven signature lower bound | Actual terminal width | Total retained states | Transitions | Recorded comparisons | Pure steps afterward |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 3 | 9 | 10 | 44 | 6 |
| 2 | 4 | 8 | 31 | 37 | 375 | 13 |
| 3 | 8 | 21 | 88 | 107 | 2,646 | 20 |
| 4 | 16 | 55 | 237 | 290 | 18,255 | 27 |
| 5 | 32 | 144 | 627 | 769 | 125,388 | 34 |
| 6 | 64 | 377 | 1,648 | 2,023 | 860,107 | 41 |
| 7 | 128 | 987 | 4,321 | 5,306 | 5,897,074 | 48 |
| 8 | 256 | 2,584 | 11,319 | 13,901 | 40,423,945 | 55 |

The separate preprocessing check runs before acquisition in the production compiler. For every listed case it returns the empty residual and a verified original source model, with zero frontier states and zero matching calls.

## 4. The incompatible coordinates survive the actual occurrence translation

Move the special pin to the middle of each triple: `s_i=3i+2`, with the other two path vertices still having private positive partners. Keep the path exclusions and the extra `s_i u_i` exclusions. Every special now has degree three.

Each original atom occurs once positively and once negatively per incident exclusion. Therefore its reduced occurrence-conflict component, after the actual constructor's padding and twin eliminations, is a star: its single positive occurrence is the center and its negative occurrences are the leaves. All opposite occurrences have different original clause owners, so these are exactly the constructed conflict edges.

For a star with at least two leaves, the greedy induced-path deletion removes its center and two leaves. Any other leaves then remain isolated outside D. For each special there are exactly three leaves, so its positive center is in D and exactly one negative leaf remains outside D. That exterior leaf is adjacent only to the special's positive center.

The original positive block `(s_i,z_i)` becomes a two-occurrence positive block. Its only D occurrence is the positive center of `s_i`; the occurrence of the isolated positive atom `z_i` remains outside. Hence:

- this block's covered bit equals selection of the special's positive center;
- the surviving exterior negative leaf's forbidden bit equals the same selection.

These are the same incompatible features as in Section 3. Distinct special signatures cannot dominate one another in the actual reduced occurrence core.

Every signature has a genuine original source model: select the chosen middle specials, set all other path variables false, set every `u_i=false`, and set all `z_i,q_i,p_i,w_i=true`. Assign every reduced occurrence the truth value of its original literal. This satisfies every reduced positive block and every opposite-occurrence exclusion. Its restriction to D has precisely the chosen signature.

Thus the raw frontier on these actual translated cores also needs at least `2^m` terminal signatures. The core has `16m−2` atoms and the acquired deletion set has `9m−6` pins: there are `3m−2` original atoms of degree at least two, and each contributes three deleted star vertices. This assertion concerns the reduced occurrence core, before the compiler's additional pure-literal pass.

For `m=1,2,3,4`, the executable check constructs the actual target, validates the constructor layout, reduces it, acquires its real D, finds the positive-center/exterior-leaf coordinates, and checks all `2^m` explicitly constructed signature models. It does not acquire the translated antichain frontier. The corresponding deletion sizes are 3,12,21,30. Calling the full compiler gives an empty pure residual in 11,23,35,47 steps, respectively.

## 5. Why lawful preprocessing eliminates both variants

In the raw family, every positive block has a private isolated positive partner: `z_i,q_i,p_i,w_i`. As long as such a block remains, its partner is a pure positive literal and permits a source-checked substitution. After these blocks disappear, all remaining clauses are negative; pure negative substitutions remove them. Interleaving other valid pure steps cannot create a clause or a new polarity. This gives a complete polynomial sequence of actual source substitutions and witness repairs.

In the reduced occurrence core, first remove the original positive blocks through their isolated positive partner occurrences. The positive centers in the occurrence stars then have only negative occurrences in the remaining conflict clauses, so setting them false clears those conflicts. The remaining occurrence blocks are positive and can be removed by pure positive choices. The same source-scanned pure-elimination procedure therefore reaches the empty formula. This family does not refute a cost theorem that includes such preprocessing.

The compiler reader binds the pure trace to the exact reduced input using both `trace.source == source` and `trace.effective_source == source`, validates each substitution, and recomputes the residual components. Its SAT result lifts the checked component witnesses through the trace and rechecks the source. Its UNSAT result must come from an actual empty residual clause or a verified rejected residual component.

A specific negative control acquires a valid pure trace after adding an empty continuation clause. That trace is a legitimate proof for the strengthened formula and would reject a satisfiable source if the extra continuation were silently accepted. `verify_reduced` rejects it because the effective source does not equal the requested source.

Pure elimination preserves existence with witness reconstruction. It does not preserve unweighted source-model counts. Protected goals or continuations must be included in the source scope used to acquire and validate the substitution; the top-level compiler currently requires no hidden continuation.

## 6. Research consequence and baseline

The positive result is stronger than complete terminal-profile enumeration: a source-acquired simulation frontier can have polynomial total size when the complete exact profile table is exponential. The raw antichain family shows that this particular strengthening alone is insufficient for a universal width bound. The new pure pass handles the displayed failure family, but a universal bound on the surviving frontier has not been proved. Exact completeness, finite termination, and polynomial per-state work remain separate from a polynomial bound on all acquired states and comparisons.

This use of simulation-compatible antichains has established precedents. Laurent Doyen and Jean-François Raskin, *Antichains for the Automata-Based Approach to Model-Checking*, Logical Methods in Computer Science 5(1:5), 2009, explain representing simulation-closed sets by incomparable elements and the need for suitable effective operations. Their method does not supply a width theorem for the present SAT source representation. [Primary publisher](https://lmcs.episciences.org/1027); [primary paper](https://lmcs.episciences.org/1027/pdf). No novelty claim is made for antichain simulation itself.
