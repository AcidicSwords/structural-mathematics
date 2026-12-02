# Two arithmetic windows in the 900-qubit decoder

The public `3fb3bafb43fe` decoder contains two windows of 9,072 unconditional Toffoli gates. In each, eight successive layers update alternating 26-word output spaces. Each layer has 27 groups of 42 Toffolis. The two windows account for 18,144 gates, 5.69% of the file's 318,962 static CCX and CCZ gates. [Public source](https://www.kaggle.com/datasets/konradbhopenottaken/qcc-light-mu-selector-dqi)

| Native interval | First KMX line | Last KMX line | Layers | Toffolis |
| --- | ---: | ---: | ---: | ---: |
| Forward | 84,553,522 | 85,375,652 | 8 | 9,072 |
| Return | 128,614,913 | 129,440,211 | 8 | 9,072 |

### The function computed by one layer

Each of the 16 recorded layer intervals contains only CX and CCX instructions. Propagating control covectors forward and output directions backward through their CX gates gives an exact binary bilinear map, up to the surrounding linear transformation. Each CCX consumes linear forms of the initial bits. The two operand spaces and output have dimensions 24, 312 and 312. Each 42-gate group has dimensions 12, 12 and 12. Within the 24-bit operand, the first two groups span independent 12-bit covector spaces.

Write the 312-by-312 binary matrix for each individual coefficient bit as $M_i$. The normalized matrices $M_0^{-1}M_i$ commute with $T=M_0^{-1}M_{12}$. An explicit cyclic vector proves that $T$ has a degree-312 minimal polynomial $p$. Every normalized matrix is consequently a polynomial in $T$. The first twelve coefficient directions form a field $F$ of order 4,096. The other twelve span $F T$. All 24 directions are independent. Multiplication by the layer's two-word coefficient therefore acts as multiplication by $a+bT$ on $\mathbb F_2[T]/p(T)$.

In every tested layer, $p$ has 13 distinct irreducible factors, each of degree 24 over $\mathbb F_2$. The calculation checks $\gcd(p,T^{2^j}-T)$ at all divisors of 24. Its degree is zero at the proper divisors and 312 at 24. All 16,777,215 nonzero coefficient inputs induce an invertible 312-bit map. The certificate checks the 4,095 nonzero constants and all 4,096 affine slopes after proving the field structure. [Exact receipts for all 16 layers](native_pencil_verification.json)

### Consequence for optimization

Twenty-six field products cannot implement this pencil by an $F$-bilinear rank decomposition. In a 26-term decomposition on a 26-dimensional data space, the output vectors and the data covectors must each form a basis. Every nonzero $F$-linear functional on the two-word coefficient space has a nontrivial kernel. On that coefficient input one rank-one term vanishes, forcing the map to be singular, in conflict with the native tensor. This argument applies to a single layer over $F$. A binary circuit, a joint construction across layers or measurement-assisted reuse has a different cost model.

The independent reset ledger finds 60 zero workspace wires across each entire native window. Inside either eight-layer chain, the even-numbered layers share one 312-dimensional output space and the odd-numbered layers share a disjoint 312-dimensional output space. Each layer has its own two-word short operand. This gives a concrete target for a joint two-bank transfer construction. A cheaper joint implementation and its agreement with the complete decoder remain open.

### Reproduce the per-layer certificates

Use Kickmix 0.1 to export the public parent's `dqi.kmb` as canonical KMX text, then run the standalone audit with Python 3.10 or later.

```sh
python native_pencils.py /path/to/parent.kmx > local-native-pencils.json
```

The [audit](native_pencils.py) uses integer bitsets and the Python standard library. It records the hash of every literal native interval, its actual gate counts and its cyclic polynomial. Line numbers refer to the original public binary export used here. The seventh-anchor candidate adds classical instructions earlier in the file.
