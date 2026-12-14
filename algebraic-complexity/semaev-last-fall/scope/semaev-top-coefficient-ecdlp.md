# A fixed grid coefficient problem equivalent to ECDLP

Let \(G\) generate a prime-order subgroup of order \(q\) of \(E(\mathbb F_p)\), with \(p>3\). Assume \(\log p=O(\log q)\) and \(q<2p\), as when the whole rational group has odd prime order for sufficiently large \(p\). This reduction concerns arbitrary classical computations on the actual curve coordinates. The coefficient is the same tensor top coefficient as in the direct last-fall proof, on per-axis grids. The quotient circuit uses oriented lifts and an integer-range mask.

## Encoding the scalar as one coefficient

Take \(r=\lceil\sqrt{\log_2 q}\rceil\) and \(d=\lceil q^{1/r}\rceil\). Both \(r,d=q^{o(1)}\), and \(2d<q\) for sufficiently large \(q\). In slot \(i=0,\ldots,r-1\) use the \(d\) points

\[
 P_{i,a}=[(a+1)d^i]G,\qquad 0\le a<d.
\]

Their abscissae form a set \(B_i\) of size \(d\). Indeed, equal abscissae would give equal or opposite points, and after cancellation of the invertible factor \(d^i\) the two positive coefficients are less than \(q/2\). Store the indicated lift for each abscissa. Let \(g_i(X_i)=\prod_{b\in B_i}(X_i-b)\) and use the split algebra \(R=\mathbb F_p[X_0,\ldots,X_{r-1}]/(g_i)_i\). At a cell \(\beta\), the labels specify digits \(a_i\), an integer \(k(\beta)=\sum_i a_i d^i\), and the ordered sum \([k(\beta)+C]G\), where \(C=\sum_i d^i\).

For input \(Q=[u]G\), with \(0\le u<q\), define an indicator \(J_Q\) on the grid. It is one precisely when \(k(\beta)<q\) and the indicated lifted sum equals \(Q+[C]G\). The indicator is supported at exactly one cell, by the uniqueness of the base-\(d\) digits of \(u\) and because two integers in \([0,q)\) congruent modulo \(q\) are equal.

There is a uniform quotient circuit of size \(q^{o(1)}\) for \(J_Q\), including its construction from the curve input. Interpolate the ordinate and each needed digit function separately on \(B_i\). The condition \(k<q\) is the lexicographic digit comparison to the fixed base-\(d\) expansion of \(q\), reading from the highest digit. Each local comparison and equality is a fixed univariate grid function. Take the sum over possible first strict comparisons, with products of the preceding equality indicators. If \(q=d^r\), all digit tuples are allowed. The indicated sum is computed by the elliptic addition formulas in the split algebra, componentwise. Use the usual finite and infinity cases with equality masks \(1-z^{p-1}\) and masked inverses \(z^{p-2}\). Repeated squaring makes the cost per group operation polynomial in \(\log p\), and testing equality to the specified target is another such mask. Straightforward interpolation and group arithmetic on all \(rd\) preprocessing points also cost \(q^{o(1)}\).

Let \(\tau\) take the coefficient of \(\prod_i X_i^{d-1}\) in the canonical normal form. Let \(k_p\in R\) be the sum of the interpolated digit functions with weights \(d^i\) reduced in \(\mathbb F_p\). By the [tensor coefficient identity](semaev-compact-indicator-extraction.md#the-coefficient-functional-in-the-extraction-problem),

\[
 \tau\!\left(J_Q k_p\prod_i g_i'(X_i)\right)
 =\sum_{\beta} J_Q(\beta)k_p(\beta)
 =u\pmod p.
\tag{1}
\]

The possible residues in \([0,q)\) number at most two and are checked by multiplying \(G\). Thus an algorithm for (1) on a uniform input point gives an ECDLP algorithm with the same success probability and only \(q^{o(1)}\) extra work. Conversely an ECDLP algorithm evaluates the scalar in (1). The equivalence is for this fixed family of coefficient instances, even though its input circuits are small, its grid coefficients are explicit before the target, and its indicator always has exactly one solution. An algorithm for canonical grid normalization on arbitrary compact quotient circuits would in particular have to handle this family.

The [Lean lemmas](SemaevRadixReadout.lean) prove uniqueness and existence of the truncated radix digit string and the reduction of the weighted tensor readout on a singleton. The elliptic encoding and circuit construction are written arguments.

## The explicit normal form is large even for this fixed grid

For a monic grid polynomial \(g_i\) of degree \(d\), the coefficient at degree \(d-1-j\) in \(g_i(X)/(X-b)\), for \(b\in B_i\), is a monic degree-\(j\) polynomial in \(b\) by synthetic division. For \(0\le j<L=\lfloor d/r^2\rfloor\), the total number of missing coefficients over all grid labels is at most \(\sum_{j<L}j<L^2/2\). At most \(L\) labels can then have fewer than \(L/2\) nonzero coefficients among those leading places. The normalized Lagrange basis has the same zero coefficients because \(g_i'(b)\ne0\).

In the full cube of digit strings the fraction hitting any such label is \(O(rL/d)=O(1/r)\). Restricting to integers below \(q\) multiplies the fraction bound by at most \(d^r/q=1+o(1)\). Hence for a uniform \(Q\), with probability \(1-O(1/r)\) every axis of the unique selected cell has a Lagrange factor with at least \(L/2\) nonzero coefficients. The canonical normal form of \(J_Q\) is the product of those factors in disjoint variables. Its monomial count is therefore at least \((L/2)^r=q^{1-o(1)}\). This is an output-size lower bound for full explicit normalization. Computing the one coefficient in (1) could avoid materializing that product.

## The output cannot be a low-degree rational function

Let \(f\) be a rational function on \(E\) with pole degree \(D\), and let \(n\) count inputs where it is defined and agrees with (1). If it is constant, \(n\le2\). Otherwise suppose first \(D<q\). For a nonzero shift \(h\in[1,q)\), a pair of successful inputs \(Q,Q+[h]G\) forces

\[
 f(Q+[h]G)-f(Q)\in\{h,h-q\}\subseteq\mathbb F_p.
\]

Neither equality can hold as an identity of rational functions. In that case the pole divisor of \(f\) would be invariant under a nonidentity translation of order \(q\). Its nonempty support would contain a full orbit of length \(q\), contradicting \(D<q\). Each of the two equations is therefore true at at most \(2D\) geometric points where both values are defined. Summing over shifts counts every ordered pair of distinct successful inputs exactly once, so \(n(n-1)\le4D(q-1)\). For \(D\ge q\) the same inequality follows from \(n\le q\). A rational output correct on a constant fraction of the group thus requires pole degree \(\Omega(q)\).

This estimate permits a compiled menu of rational formulas with arbitrary target-based routing. A rational formula with \(l\) coordinate leaves uses numerator and denominator of pole order at \(O\) at most \(3l\), by induction on arithmetic operations, so its function has pole degree at most \(3l\). Count correctness of each formula over all input points before assigning them to menu entries. If the total number of leaves plus the number of menu entries is at most \(W\), the union of their correctness sets has size \(O(W\sqrt q)\). Hence even with free routing an explicitly compiled menu needs \(\Omega(\sqrt q)\) total work to recover (1) on a constant fraction. Shared scalar circuits can have exponentially larger pole degree than their size. The pole-degree result alone leaves open a square-root lower bound for arbitrary programs computing this coefficient, which would settle the same bound for unrestricted ECDLP by (1).

Two extensions treat [algebraic root outputs](semaev-algebraic-output-bound.md) and [arbitrary powers of rational inputs](semaev-powered-output.md). The latter uses small simultaneous exponent residues and the action of multiplication by fixed integers on the curve. For general symbolic coefficient extraction there is also a [permanent reduction](semaev-symbolic-coefficient-circuits.md), whose independent coefficient inputs are absent from this radix instance.
