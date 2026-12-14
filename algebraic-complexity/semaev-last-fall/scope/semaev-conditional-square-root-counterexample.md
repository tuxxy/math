# Fixed-shift relations and the conditional square-root counterexample

Liu, Zhang, and Ren's Theorem 1.1 makes the broad square-root conjecture incompatible with its stated tensor-contraction premise. The comparison still holds in an index-calculus model that charges all preprocessing, requires a challenge-independent factor base without its logs, and requires a full-rank certificate consisting of genuine group relations. The following argument checks those requirements from the same relations in their §4. It does not depend on proving any new contraction bound. [Liu–Zhang–Ren, Theorems 1.1, 3.1, and 4.3](https://opencryptology.org/2026/3020.pdf).

## The exact conditional interface

Let \(G=\langle P\rangle\) be the group of an elliptic curve over \(\mathbb F_p\) of prime order \(q\), and let \(b=\lceil\log_2 p\rceil\). Use Theorem 3.1 to fix and list the factor points \(A_1,\ldots,A_n\), keeping the factor blocks as separate indices even when point values repeat. This step uses the curve and the public parameters. Its factor-base construction and tuple enumeration do not use the challenge \(H\). The set \(\mathcal T\) of block-respecting tuples maps onto \(G\) by the group sum \(v(X)\). Write \(c(X)\in\mathbb Z_{\ge0}^n\) for a tuple's multiplicity vector. Every tuple has \(2m\) entries, with \(m=\Theta((\log b)^{1/4})\) for the stated parameter choice.

The unknown vector \(\lambda\in\mathbb F_q^n\) has \([\lambda_i]P=A_i\). From a canonical tuple \(U_i\) for each \(A_i\) and one \(U_P\) for \(P\), impose

\[
 y_i=c(U_i)\cdot y\quad(1\le i\le n),\qquad c(U_P)\cdot y=1.
\]

The true \(\lambda\) is feasible. A fixed-shift pair is \(X,Y\in\mathcal T\) with \(v(Y)=v(X)+P\). It supplies the genuine group relation and scalar equation

\[
\sum_i[c_i(Y)-c_i(X)]A_i=P,
\qquad (c(Y)-c(X))\cdot y=1.
\]

The conditional subroutine needed here receives a feasible \(y\) and returns a fixed-shift pair that violates its assigned equation if one exists. Their Lemma 4.2 and Theorem 4.3 implement this using exact contraction and prefix pins. Their normalization and compatibility argument gives the following rank certificate. [Liu–Zhang–Ren, Proposition 4.1 and §4.2](https://opencryptology.org/2026/3020.pdf#page=14).

## Why verified rows suffice at full rank

Suppose a feasible \(y\) satisfies every fixed-shift row. If two tuples represent the same group element \(g\), compare both with any tuple for \(g+P\). Both receive the same assigned value \(c(X)\cdot y\). Thus these values descend to \(f:G\to\mathbb F_q\) with \(f(g+P)=f(g)+1\). The row at \(U_P\) gives \(f(P)=1\), whence \(f(0)=0\) and \(f([a]P)=a\) for every \(a\in\mathbb F_q\). The rows at each \(U_i\) now force \(y_i=f(A_i)=\lambda_i\).

At any earlier stage, use linear algebra over \(\mathbb F_q\) to check the rank of the collected rows. If their affine solution space has at least two elements, pick any two distinct feasible vectors. At most one is \(\lambda\). At most two calls to the same separation procedure therefore find a genuine row violated by a feasible vector. That row is independent of the old rows. Indeed, the difference between the violating vector and \(\lambda\) is annihilated by every old row, while its pairing with the new row is nonzero. After at most \(n\) rank increases, the factor columns have full rank, and the recovered factor logs are uniquely determined by the verified rows. The [Lean companion](SemaevFixedShiftCertification.lean) checks descent to the generator coordinate and the independence argument.

The full-rank preprocessing uses only \(G,P\) and the factors. For a challenge \(H\), one more tuple from Theorem 3.1 represents \(H\), and its scalar right-hand side is obtained by the now certified factor logs. All matrix operations have cost polynomial in \(n,b\). The original bounds have \(n=2^{O(b/m)}=p^{o(1)}\), and the number of calls for this rank criterion is polynomial in \(n,b\). The whole process, including preprocessing, retains the conditional \(p^{o(1)}\) bound. Hasse's bound makes this \(q^{o(1)}\) for prime-order curves. Thus even a requirement to certify every factor log by independent verified relations does not rescue a general square-root conjecture when this relation search is permitted.

## What remains conditional

The critical external premise is the quantitative Cauchy–Hermite Boolean tensor-contraction construction. It operates on Boolean networks with local tensor entries in truncated power-series rings modulo a power of two. Liu, Zhang, and Ren need both ordinary contractions in Theorem 3.1 and the terminal-preserving extension in Theorem 4.3. For the seed moments in Theorem 3.1, the stated network size is \(O(mb)\), so the Appendix D rate gives an exponent \(O(mb/\sqrt{\log(mb)})=O(b/(\log b)^{1/4})\). The separation step in Theorem 4.3 needs exact contraction with the factor-base address lookups, and gives the larger exponent \(O(b/\sqrt{\log\log b})\). The public OpenAI Lean scope is a fixed-arity CNF counting theorem. Our Lean file checks the rank certificate, while the two quantitative contraction steps remain the analytical dependencies of this comparison. [OpenAI, Appendix D statement](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex). [Appendix D quantitative proof](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex). [OpenAI Lean scope](https://github.com/openai/math/blob/main/lean/docs/378.md).

A separate check of the arithmetic encodings in §2 found an operand-validity condition in the five-branch adder. On \(y^2=x^3+x+1\) over \(\mathbb F_5\), its branch equations alone would pass the invalid affine word \((0,0)\) through the identity branch. The separate curve-membership constraints are imposed on the initial points in §§3–4. Induction on the addition chain then gives valid operands at every call. Exact finite checks of the multiplication, modular arithmetic, and addition rules found no inconsistency in the composed gadgets on the tested inputs. This leaves the asymptotic contraction premise as the open dependency of this audit. [Liu–Zhang–Ren, §§2–4](https://opencryptology.org/2026/3020.pdf#page=10).

There is a counting obstruction to replacing the weighted contraction by a generic fixed-width CNF encoding of each lookup. For fixed clause width \(w\), there are \(O_w(v^w)\) distinct clauses on \(v\) named Boolean variables. Hence there are at most \(2^{O_w(v^w)}\) such formulas, even allowing every non-address and non-output variable to be existential. The graph of an arbitrary one-bit table on \(k\) address bits has \(2^{2^k}\) possibilities. Any compiler for all these tables therefore needs \(v=\Omega_w(2^{k/w})\) variables on some input. For \(k=\Theta(b/m)\) in the preprint's lookup layer this gives no near-linear-in-\(b\) variable bound. This argument concerns representing unrestricted table graphs, and leaves open whether the particular tables arising in the relation search have additional exploitable structure. It explains why a black-box conversion to fixed-width CNF cannot justify substituting the public Lean counting result for the quoted weighted contraction.

Our capped degree theorem concerns a uniform shared grid and derivations over \(\mathbb F_p\). These fixed-shift rows are certificates for recovery after a witness has been located. They impose no restriction on the circuit locating that witness. The conditional conflict is with a general work lower bound for index calculus, even with full-rank recovery and charged preprocessing.
