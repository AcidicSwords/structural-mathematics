# What can one new arithmetic value change?

The scored portfolio uses 125,222 instructions. Give each puzzle unlimited registers and allow any arithmetic recipe, any order and at most one distinct integer outside its current dictionary. The exact minimum in this larger-register model is **125,219**. On 997 of the 1,000 puzzles even this relaxation gives the current physical program length. To reach 122,629 on the real machine, **at least twelve puzzles must each introduce at least two distinct new integer values**. [Scored starting portfolio](certificates/public_update_replay.json) · [All counts and three exceptional rows](certificates/one_new_radius.json) · [48-register fixed-dictionary theorem](CUT_INTERFACES.md)

## From a first write to a finite minimum

Take the set $S$ of positive starting values, target set $T$, positive bound $L$, and the set $D$ of every value observed in the supplied legal trace. For an allowed set $B$, close $S$ by repeatedly adding every legal arithmetic result in $B$ whose operands have appeared. This is precisely the set reachable with persistent storage. The rounds of the closure give a realizing order. Every program in a smaller physical register file projects to such an order by recording the first appearance of each distinct value. The organizer credits targets at any time during a trace.

Write $n=|D\setminus S|$. Suppose $h$ outside $D$ occurs. Before its first write all operands belong to $D$. Thus every possible $h$ is among the bounded one-operation outputs of pairs in $D$, including repeated operands. After $h$ appears, each new old value comes from an old pair, $h$ and one old value, or two copies of $h$. For an old output $z$ and an old operand $a$, invert all four operations in both orders. The possibilities for $h$ are $z-a,a-z,z+a,za,z/a,a/z$ with positivity, divisibility and bounds enforced. Repeated use of $h$ can also give $2h$ or $h^2$. The quotient $h/h=1$ can always be supplied by a positive start divided by itself. Rules requiring their own output as input contribute no first write.

For fixed $h$, an omission set $U\subseteq D\setminus(S\cup T)$ is feasible precisely when closure inside $(D\setminus U)\cup\{h\}$ reaches both $T$ and $h$. With no new value, omit $h$ from this test. A feasible $U$ gives a program using at most $n-|U|+[h\text{ used}]$ writes. Conversely every program pays at least this price for its own exact omissions. Maximizing feasible omissions for each $h$ and taking the minimum price gives equality. This count uses distinct first writes, irrespective of the sizes of the integers.

Each jointly omitted value can also be omitted alone. The checker computes all singleton-deletion closures simultaneously, one bit column per omission. In each such column the first availability of $h$ is determined entirely by closure without $h$. The column then propagates later uses of $h$. Only subsets of individually feasible deletions could improve the attained no-new-value cost. The checker tests their joint closure. This last test handles circular support and handles two individually possible deletions that conflict. Worst-case subset search is exponential in the number of surviving singletons. The reduction does not assume sparsity for correctness. [Algorithm and independent direct search](certificates/one_new_value.py)

## Which changes survive?

| Puzzle | Current physical length | Old values, persistent | One new value, persistent |
|---|---:|---:|---:|
| 0051 | 261 | 260 | 260 |
| 0129 | 256 | 256 | 255 |
| 0470 | 240 | 239 | 239 |

On 0129 a program in persistent storage can introduce 692 and omit 1 and 12,199. A realizing physical program still has to fit 48 registers. On 0051 and 0470 the existing gap between persistence and physical storage persists in the lower-bound calculation. The fixed-dictionary proofs exclude a physical saving on both of those puzzles when zero new values are allowed.

Write $b_i$ for each row's exact persistent one-new-value cost and $t_i=|T_i\setminus S_i|$ for an unconditional floor. If at most $k$ rows use two or more new integers, the whole score is at least $\sum_i b_i$ minus the $k$ largest values of $b_i-t_i$. This gives **122,702** with eleven unrestricted rows and **122,477** with twelve. The second number leaves the question open at twelve. A given integer used in different puzzles is counted against each puzzle's own dictionary.

The scored run enumerated **23,401,033** possible first new integers counted separately per row. An independent breadth-first enumeration on positive integers through eight agreed on **9,838** reachable dictionaries and target-set comparisons. Run the following from the repository root with the original puzzle CSV and the exact public portfolio identified in the receipt.

```sh
python competitions/santa-2026/certificates/one_new_value.py "$PUZZLES" "$PORTFOLIO" "$RUN/one-new.json" --workers 4 --leader 122629
```
