# Notation and executable correspondence

| Symbol | Mathematical role | Reference representation |
|---|---|---|
| d | Number of formal positive parameters | `Circuit.d` |
| s | Number of DAG nodes | `len(Circuit.gates)` |
| g, r | Gate, chosen root | Topological integer gate indices, `root` |
| Q, P | Positive polynomial functions encoded by circuits | `Circuit` |
| alpha, beta | Nonnegative integer exponent vectors | Integer tuples of length d |
| x^alpha | Product of coordinate powers | Leaf exponent data, not expanded in checker |
| w | Direction in logarithmic coordinates | Rational vector; rate verifier requires each w_i>=1 |
| a | Positive amplitude of monomial approach | Positive rational vector in reference |
| rho | max_i x_i on the unit positive box | Analytical normalization, not a circuit opcode |
| N(Q) | Convex hull of actual nonzero support exponents | Implicit image of feasible flow, not explicitly constructed |
| m_Q(w) | Minimum exponent pairing | `Circuit.order(w)` |
| c_Q(w,a) | Leading coefficient on a*t^w | Second component of `Circuit.leading(w,a)` |
| m_g, e_g1,e_g2 | Gate occurrence mass and operand-slot masses | `masses`, `edges`; leaves have empty slot tuple |
| F(Q) | Feasible flow polytope | Linear laws checked by `flow_projection` |
| v(f) | Projected exponent barycenter | Return value of `flow_projection` |
| s_i (slack) | alpha_i-v_i(f); distinct from s=gate count | `check` result `slack` |
| Delta | Largest nonnegative uniform rate, if bounded | `check` result `delta` |
| K(f) | Concave log-mass/entropy functional | `entropy_interval` bounds |
| delta | Requested nonnegative rate | `constant_certificate(...,delta,...)` |
| C_delta | Best uniform multiplicative constant at rate delta | Represented by interval for -log2 C_delta |
| u | Nonnegative log coordinates x_i=2^(-u_i) | Rational vector in `circuit_log_interval` |
| R | Actual signed residual polynomial | Explicit dictionary of combined nonzero coefficients in IG.08A, or positive residual root in IG.08B |
| None | Reference unresolved certificate or structural zero in a typed context | Never interpreted as a numeric zero or a proof |

All orders and LP certificate components are exact rational values. The directional oracle uses real weights in the theorem; the implementation supports rational weights. The constant interval bounds real logarithms by exact rational arithmetic; no arbitrary-real or infinite-precision value object is materialized. Positive-circuit assumptions are explicit: every leaf coefficient is positive, exponents nonnegative integral, only + and * in the polynomial carrier. Positive rational DAGs are lifted separately. Signed support means the actual combined nonzero coefficients, not occurrence support before cancellation.
