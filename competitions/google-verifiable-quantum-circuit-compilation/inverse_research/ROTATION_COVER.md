# How many distinct fine rotations must inverse square root use?

On the organizer's entire domain, the minimum number of fine diagonal rotations needed to **represent** the prescribed phases lies between **23 and 29**, if Boolean control functions may be supplied at arbitrary cost. The upper bound is a single list of 29 angles for every input. Its 32-wire readout also uses one T and two Clifford gates. Kickmix executed the serialized readout for all 3,133,452 selected words, checked all phases and restored every word. The public 36-qubit inverse circuit uses 33 fine rotations and also computes its controls from the original integer. [29-angle native replay](rotation_codec.json) · [Complete public-circuit comparison](README.md) · [Organizer metric](https://www.kaggle.com/code/metric/google-quantum-ai-metric)

## The lower bound comes from reflected pairs

With the classical input and all measurement outcomes fixed, the diagonal phase on a computational-basis integer is a sum of a subset of the fine angles, plus a multiple of $P=1/8$ turn. Clifford and T phases, and signs paid to restore measured work, are all multiples of $P$. A gate skipped on a branch contributes zero. Boolean arithmetic and scratch space may be arbitrary. This argument applies to the competition basis-preserving gate language with its fair input-independent measurement transcript. An affine fixed offset does not affect the counting argument.

Choose one witnessing bit pattern per reached interval for inputs $256\le x\le E=3{,}133{,}452$. The organizer rounds actual phase to the nearest $2^{-64}$ turn. Enlarge each integer target interval by a whole unit on either side. The resulting $N=3{,}133{,}197$ intervals are disjoint and lie in an arc of length strictly less than $P/2$. Two complementary patterns add to a single constant modulo $P$. For every pair of chosen complements the real sum therefore has the **same lift** $t$. Write $\epsilon=2^{-23}$ and $\lambda=(1-\epsilon)/\sqrt E$. The finite verifier checks with integer squares that each enlarged interval lies inside $[(1-\epsilon)/\sqrt x,(1+\epsilon)/\sqrt x]$. The larger representative of a used pair lies between $t/2$ and $t-\lambda$. Distinct pairs consume distinct upper representatives, so their number is bounded by the count of integers in

$$
\left[\frac{(1-\epsilon)^2}{(t-\lambda)^2},\ \frac{4(1+\epsilon)^2}{t^2}\right].
$$

For $A>B>0$ and $t>\lambda$, differentiation gives $\max_t(A/t^2-B/(t-\lambda)^2)=(A^{1/3}-B^{1/3})^3/\lambda^2$. The rational upper bound $1.587402$ for $(4((1+\epsilon)/(1-\epsilon))^2)^{1/3}$ limits the interval to **635,082 integers**. An independent partition of all possible centers into 519,550 bins gives 635,615. In a family of $2^r$ patterns, a subfamily can contain at most $2^{r-1}$ singly represented pairs plus one extra member for each jointly represented pair. Lean proves this counting inequality for an arbitrary fixed-point-free involution on a finite ordered type. Hence $2^r\ge 2(N-635082)=4{,}996{,}230$ if every interval is reached. A transcript with at most 22 fine angles misses **at least 400,963 distinct inputs**. Input-independent random transcripts subject to the same cap inherit this lower bound in expectation under uniform inputs. For $r=0$, at most one of the disjoint intervals can be reached. [Lean counting lemma](RotationCover.lean) · [Exact envelopes and exhaustive target check](rotation_cover.py) · [Organizer-matched lower-bound receipt](rotation_cover.json)

## The construction puts more phase points where tolerances are narrow

Measure angles in units of $2^{-96}$ turn, let $J=2^{24}$, and let $D$ be the nearest multiple of four units to $2.668\cdot10^{-10}$ turn. Four binary angles select $iA$, $0\le i<16$, with $15A$ equal to $P+D/2$ up to rounding. One angle selects $bH$, for $b=0,1$, where $H=(K+1/4)D$ is a little larger than $A-(J-1)D$. Twenty-four signed binary multiples of $D$ select all $(j-T)D$, $0\le j<J$. Choose a fixed 24-bit $T$ and negate precisely the angles at its set bits. The actual selection word for $j$ is $j\mathbin{\mathrm{xor}}T$. Modulo $P$ the response set is thus

$$
\{\,iA+bH+(j-T)D:0\le i<16,\ b\in\{0,1\},\ 0\le j<J\,\}.
$$

In particular the first and last $i$ cells overlap after reduction modulo $P$, with a displacement of about half a step. Inside each cell the two $b$ runs overlap with a displacement of a quarter step modulo $D$. Their common interval stretches from approximately 0.00055600006 to 0.00117498453 turn. It includes the smallest target $1/\sqrt E$, where the relative error requirement allows the least absolute error. Outside the overlap, larger target tolerances permit wider spacing. The proof of coverage uses the actual integer inputs, also accounting for the wrap of the large targets through multiples of $P$.

For each $x$, a search over the 32 possible $(i,b)$ chooses a candidate $j$. Integer arithmetic decodes the actual 32 bits, including the selected multiple of $P$, and checks the exact organizer tolerance. The independent simulator reads those same bits and executes the KMB file. The minimum remaining margin is **5,982,580 units of $2^{-64}$ turn**, attained at $x=3{,}133{,}442$. No floating comparison certifies any phase. The separately constructed 30-angle family uses only a wrapped uniform grid. Its complete physical replay leaves a larger minimum margin of 76,232,093 units. Margin affects the organizer's rotation synthesis price. [29-angle compiler and integer verifier](rotation_codec.py) · [30-angle construction](folded_angles.py) · [30-angle receipt](folded_angles.json)

## Computing the 30-angle selection from the raw input

The simpler wrapped grid also has a complete reversible implementation. Its integer selector starts by computing $G=\lfloor 4\cdot2^{64}/(\delta\sqrt x)\rfloor=\operatorname{isqrt}(C\mathbin{\mathrm{div}}x)$ for the public step $\delta=2{,}181{,}570{,}689$ in units of $2^{-64}$ turn and $C=\lfloor 16\cdot2^{128}/\delta^2\rfloor$. The equality follows by squaring each candidate integer and multiplying by the positive integer $x$. A non-restoring division streams the digits of the public constant. A non-restoring square root reuses the quotient wires. Computing the wrap, rounding and coarse phase then uses 34 further Boolean products. The circuit applies its rotations and reverses the address computation. Kickmix replayed the serialized circuit on **every original integer** and checked the phase, input and zero scratch. It uses **192 qubits**, **4,436 charged gates** before angle synthesis, one T and 30 fine rotations. Even its pre-synthesis qubit–gate product, 851,712, exceeds the measured incumbent cost of 60,127.76. The 29-angle circuit above currently has an externally computed selector. [Complete 30-angle circuit](folded_selector.py) · [Raw-input native receipt](folded_selector.json)

In the organizer Linux environment, with fresh output paths, run the commands below from this directory. The two native runs apply their readouts to every externally selected address. A complete submission must also implement and restore the address computation on the prescribed quantum input.

~~~sh
python rotation_cover.py lower.json --host-check
python rotation_codec.py upper29.json --native
python folded_angles.py upper30.json --native
python folded_selector.py raw30.json --emit raw30.kmb --native-all
~~~
