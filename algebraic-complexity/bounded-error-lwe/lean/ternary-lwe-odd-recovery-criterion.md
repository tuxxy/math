# A two-level criterion for linear recovery in random ternary LWE

The target is the uniform-right-hand-side refutation problem at degree \(D\) on the scale \(n/\sqrt h\), with \(m=nh\) and \(h\) polylogarithmic. By the [marked-row reduction](ternary-lwe-refutation-reductions.md#random-refutation-is-marked-linear-recovery-with-zero-errors), it suffices to show incomplete linear recovery in the symmetric zero-right-hand-side system with one more variable and one more sample. The transfer costs at most two degrees and \(o(1)\) in probability in this regime. The criterion below allows intermediate degree falls. Its random feasibility at the decoder scale remains open.

## The exact random system after normalizing a sample basis

Write \(N,M\) for the dimension and sample count of the symmetric system, and take \(q>3\) prime. Use the first \(N\) sample forms as coordinates \(y_j\) if their matrix is invertible. This event has probability at least \(1-1/(q-1)\). Conditional on this basis, the remaining coefficient vectors \(a\in\mathbb F_q^N\) are independent and uniform. A linear change preserves the literal degree cap. Below degree \(q\) the field equations do not fit. At or above \(q\) their span is generated at degree \(q\) by the coordinate ternary cubics: Frobenius transports their span under the linear change, and \(y_j^q-y_j\) is a direct degree-\(q\) multiple of \(y_j^3-y_j\). Hence the field equations impose no additional obligation at any cap.

Work in the split ternary algebra
\[
 R=\mathbb F_q[y_1,\ldots,y_N]/(y_j^3-y_j)_j .
\]
The fixed normal form has exponents \(0,1,2\) in each variable. For each of the \(M-N\) remaining samples the seed is
\[
 g_a=\operatorname{NF}\!\left[(a\cdot y)^3-\sum_j a_jy_j^3\right].
\]
The expression inside the brackets differs from the original cubic by a linear combination of the basis cubics, at cap three. In normal coordinates its only linear terms are \(\sum_j(a_j^3-a_j)y_j\). All other terms have degree three.

The closure in \(R\) uses normalized coordinate products only when the predecessor has degree at most \(D-1\). This gate refers to the predecessor before multiplying. Every coordinate multiplication in a literal proof projects to a legal normalized operation, since reduction never increases degree. Conversely each normalized step lifts by multiplying the normalized predecessor at the literal cap and subtracting degree-bounded multiples of the coordinate ternary cubics. Every linear consequence is already in normal form. These statements also hold for linear combinations, so recovery of the linear forms is identical in the two models.

## One odd space and one restriction map

Choose an odd cap \(D\ge3\), rounding a desired cap up by at most one. Let \(P\) be the space of odd normal polynomials through degree \(D\) and \(L\subseteq P\) the space through degree \(D-2\). Odd means that replacing \(y\) by \(-y\) negates the polynomial. Let \(P_1\) denote the homogeneous linear subspace, \(E_0\subseteq P\) the span of the normalized seeds, and
\[
 B_{ij}:L\longrightarrow P,\qquad B_{ij}(f)=\operatorname{NF}(y_i y_j f).
\]
The odd part of the full capped space is the least subspace \(W\subseteq P\) containing \(E_0\) and satisfying \(B_{ij}(W\cap L)\subseteq W\) for all \(i,j\).

Indeed parity projections commute with linear combinations and interchange under coordinate multiplication. All input seeds in the quotient are odd. An odd predecessor of a legal coordinate multiplication has degree at most \(D-2\), because \(D\) is odd. Conversely an even row inside the cap always has degree at most \(D-1\). For any candidate \(W\) of the stated kind, take the even subspace spanned by \(\operatorname{NF}(y_i f)\) with \(f\in W\cap L\). Its direct sum with \(W\) is closed under each legal coordinate multiplication: odd to even uses the definition, and even to odd uses the pair condition on the generators of the even subspace and then linearity. Therefore it contains the full capped space. In the other direction every pair operation is two legal coordinate multiplications on its predecessor. This proves equality and allows even rows produced by cancellation.

**Remaining proof obligation.** For the above random \(a\) and an odd \(D\) on the target scale, find with probability \(1-o(1)\) a subspace \(K\subseteq P^\ast\) with
\[
 K\subseteq E_0^\perp,\qquad
 B_{ij}^\ast K\subseteq \operatorname{res}_{L}(K)\quad\text{for every }i,j,
 \qquad
 \operatorname{res}_{P_1}(K)\ne0.                                      \tag{1}
\]
This condition is **equivalent** to incomplete linear recovery at \(D\). For a candidate let \(W'=K^\perp\). The restriction of \(K\) to \(L\) is the annihilator of \(W'\cap L\) in \(L^\ast\), by finite-dimensional duality. Hence the first two conditions give a valid primal invariant \(W'\). The last condition ensures that \(W'\) misses a linear form. Conversely use the annihilator of the actual capped odd space. The argument requires only two spaces of row degrees and does not ask that any particular collection of homogeneous syzygies generate all cancellations.

For finite tests the maximal possible \(K\) is the fixed point of the decreasing iteration
\[
 K_0=E_0^\perp,\qquad
 K_{t+1}=K_t\cap\bigcap_{i,j}(B_{ij}^\ast)^{-1}
                       \bigl(\operatorname{res}_{L} K_t\bigr).
\]
The primal equivalent starts with \(W_0=E_0\) and repeatedly adds \(B_{ij}(W_t\cap L)\). Compute the intersection with \(L\) before forming the products. Inspecting only the degrees of the current basis rows can miss linear combinations whose degree has fallen. Also, a rank defect on one special instance does not alone give a random-law theorem for this iteration, since both the spaces and their intersections can change.

## A sufficient test using one moment functional

For an even integer \(k\ge0\), take a functional \(\lambda\) on the odd normal polynomials through degree \(D+k\). Let \(M_{d,j}(\lambda)\) have rows indexed by odd normal monomials of degree at most \(d\) and columns indexed by even normal monomials of degree at most \(j\). Its entry at \((f,g)\) is \(\lambda(\operatorname{NF}(fg))\). The following three conditions imply (1):

1. \(\lambda(\operatorname{NF}(g_a g))=0\) for each seed \(g_a\) and each even normal monomial \(g\) of degree at most \(k\).
2. \(\lambda(y_i)\ne0\) for some \(i\).
3. \(\operatorname{rank} M_{D-2,k}(\lambda)=\operatorname{rank} M_{D-2,k+2}(\lambda)\).

Indeed take \(K\) to be the column span of \(M_{D,k}(\lambda)\). The column for \(1\) detects the chosen coordinate, and the first condition annihilates the seeds. Pulling a column back by \(B_{ij}\) gives a column indexed by the even monomial \(\operatorname{NF}(y_i y_j g)\) of degree at most \(k+2\). The rank equality says all those columns lie in \(\operatorname{res}_{L}(K)\). This is a more restrictive construction than (1), and its feasibility under the random law has not been established. The case \(k=0\) would give a one-dimensional \(K\), which is excluded by the last section on unique-zero instances.

## A deterministic gap in the possible linear ranks

Assume the sample forms span and zero is the only solution over \(\mathbb F_q\). For **any** cap \(D\ge3\), either all linear forms are derivable, or the codimension \(k\) of the derived linear subspace in \(P_1\) is at least \(\lceil D/2\rceil\).

To prove this, use derived linear equations as coordinates and set them to zero. This projection can be replayed at the same cap: each difference from substitution is a sum of multiples of the derived linear equations, each of degree at most the degree of the original row. Choose \(k\) of the projected sample forms giving coordinates on the remaining variables, which is possible because the projected forms still span. Their cubic equations give a ternary normalization on \(k\) variables. Every normal polynomial has degree at most \(2k\). If \(D\ge 2k+1\), every multiplication of a normalized derived row by a coordinate is legal before reducing it again. The normalized derived subspace is then an ideal in the split ternary algebra. It contains the remaining cubic inputs, whose common zero set consists of zero alone. In a product of fields their ideal contains every coordinate function that vanishes at zero. Thus all \(k\) residual coordinates are derivable, contrary to \(k>0\). This proves the gap. It means that a certificate detecting just one linear form in (1) would already imply a rank defect of order \(D\) in the actual closure.

## A limitation of one-dimensional dual certificates

With the same uniqueness premise, \(K\) in (1) cannot be one-dimensional. If \(K\) were spanned by \(\lambda\), write \(v_i=\lambda(y_i)\) and choose \(r\) with \(v_r\ne0\). The pair condition gives scalars \(c_{ij}\) such that
\[
 \lambda(\operatorname{NF}(y_i y_j y_k))=c_{ij}v_k .
\]
Symmetry gives \(c_{ij}v_r=c_{jr}v_i\) and \(c_{jr}v_r=c_{rr}v_j\). The equation \(y_r^3=y_r\) gives \(c_{rr}=1\). It follows that \(w_i=v_i/v_r\) has \(w_r=1\), obeys \(w_i^3=w_i\), and gives \(\lambda(\operatorname{NF}(y_i y_j y_k))=v_r w_i w_j w_k\). Thus \(\lambda\) on all linear and cubic polynomials is \(v_r\) times evaluation at \(w\). Annihilation of the seeds says that \(w\) is a nonzero solution, a contradiction.

The [Lean companion](TernaryLWEOddRecovery.lean) checks the linear-algebra equivalence for the pullback condition and the rank-one cubic-moment identities. The normalization, cap simulation, and rank gap above are written proofs.
