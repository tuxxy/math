# Fixed-grid residue tests for bounded Semaev chain witnesses

Let \(E/\mathbb F_p\) be a smooth short Weierstrass curve of odd prime group order \(q_E\), with \(p>3\). Fix any set \(B\) of \(N\) distinct nonidentity rational abscissae, and let \(C=x^{-1}(B)\subset E(\mathbb F_p)\). Then \(|C|=2N\). Work over \(\overline{\mathbb F_p}\) and fix \(3\le r<q_E\). For \(\mathbf P\in C^r\), put \(S_j=\sum_{i\le j}P_i\). Call a tuple good if \(S_j\ne O\) for \(2\le j\le r-1\). On good tuples set \(x_i=x(P_i)\), \(u_j=x(S_j)\), and

\[
 f_{\mathbf P}(t)=S_3(u_{r-1},x_r,t).
\]

These points satisfy all forward equations of the [ternary chain](semaev-chain-coefficient-test.md). Thus any polynomial equality \(F_r z=1\) modulo the earlier chain equations and the grids gives \(f_{\mathbf P}(t)z(\mathbf P)=1\) on all good tuples. The following test concerns witnesses \(z\) with specified exponent bounds.

Choose a threshold \(H\ge1\), an integer \(0\le K<r\), and integers \(B_j\ge1\) for \(2\le j\le r-1\). In every monomial of a masked witness, at most \(K\) exponents of original variables are at least \(H\), and the exponent of \(u_j\) is at most \(B_j\). Put

\[
 D_i=2\sum_{j=\max(2,i)}^{r-1} j(B_j+1),
 \qquad \tau_i=D_i+2(H-1),
 \qquad \theta=\min_i(2N-\tau_i).
\]

Assume \(\theta>0\). Define \(L_i\subset \overline{\mathbb F_p}^{C}\) as the evaluation vectors of functions on \(E\) with their only possible pole at \(O\), of order at most \(\tau_i\). Put

\[
 M=\max_{I\subseteq\{1,\ldots,r\},\ |I|=K+1}\ \prod_{i\in I}(\dim L_i+1),
 \qquad J=|x(rC\setminus\{O\})|,
\]

where \(rC\) is the group sumset with repetitions allowed. If

\[
 J>\frac{2(2N)^r}{\theta^{r-K}},
\]

then there is a fixed tensor probe, using at most \(M\) good lift tuples, that excludes masked witnesses for \(1\) at all but at most \(2M\) finite targets outside \(x(rC\setminus\{O\})\). This result uses a fixed grid and does not require random label specialization.

Expansion of a shorter sumset also suffices. For \(m\le r\), adding any fixed \((r-m)\)-term sum embeds a translate of \(mC\) in \(rC\). Thus \(J\ge (|mC|-1)/2\), using the two-to-one abscissa map on nonidentity rational points.

## Clearing the auxiliary poles

On \(E^r\) let \(O_i\) be the coordinate origin divisor, let \(Z_j\) be the divisor \(S_j=O\), and let \(Z_{a-b}\) be the divisor \(P_a-P_b=O\). The theorem of the cube for the symmetric line bundle \(\mathcal O_E(O)\) gives the line-bundle equivalence

\[
 Z_j+\sum_{1\le a<b\le j} Z_{a-b}\ \sim\ j\sum_{i\le j}O_i.
\]

Indeed, expansion of the pullback along a sum of homomorphisms gives the product of individual pullbacks and the pair cross terms. For each pair, the pullback along the difference contributes the same two individual terms and the inverse cross term. This gives \(j\) copies of each coordinate line bundle and cancels all cross terms. [Milne, Corollary 5.3](https://www.jmilne.org/math/CourseNotes/AVc.pdf#page=28)

Choose a nonrational point \(R\in E(\overline{\mathbb F_p})\) with \(R\ne -R\). Weight the displayed equivalence by \(2(B_j+1)\), and replace each contribution \(2(B_j+1)Z_{a-b}\) by

\[
 (B_j+1)\big(Z_{a-b=R}+Z_{a-b=-R}\big).
\]

The replacement is linearly equivalent by the divisor of \(x(P_a-P_b)-x(R)\). Neither translated divisor contains a rational tuple. The resulting effective divisor, summed over all prefixes, is linearly equivalent to \(\sum_i D_i O_i\). Hence it is the divisor of zeros of a section of \(\mathcal O_{E^r}(\sum_i D_i O_i)\). View this section as a rational function \(h\) with possible coordinate poles at \(O_i\). At a tuple of \(C^r\), \(h\) is nonzero exactly when the tuple is good. Its vanishing order on \(Z_j\) is at least \(2(B_j+1)\). This pays for the double pole of \(x(S_j)\) raised to any exponent at most \(B_j\) while retaining at least a double zero on \(Z_j\).

One may take the section and all subsequent probes over \(\mathbb F_p\). Choose \(R\) to be a nonidentity Frobenius anti-invariant point. Such points form the rational group of the quadratic twist, whose order \(2p+2-q_E\) is odd and at least three by Hasse. Then \(R\) is nonrational and its pair \(\{R,-R\}\) is Frobenius stable. Normalize \(h\) to take value one at a rational diagonal tuple \((P,\ldots,P)\) with \(P\in C\). This tuple is good since \(r<q_E\). The divisor of \(h\) is Frobenius stable, so the Frobenius conjugate differs by a constant and normalization makes that constant one.

For a monomial \(x^{\alpha}u^{\beta}\) in a masked witness, the rational function \(h x^{\alpha}u^{\beta}\) therefore has poles only on the coordinate origins, of orders at most \(D_i+2\alpha_i\). This follows by checking prime divisors on the smooth product. Away from the coordinate origins the spare vanishing order also makes the cleared monomial zero at every bad tuple. By the product formula for sections of an external tensor product, the function is a linear combination of tensor basis elements whose \(i\)-th pole degree is at most \(D_i+2\alpha_i\).

## Tensor-code distance and a sparse probe

The evaluation space on \(C\) has basis given by \(x^a,yx^a\) for \(0\le a<N\). Indeed, modulo \(y^2=x^3+a_4x+a_6\) and the grid polynomial in \(x\), evaluating at the two points of each abscissa kills both coefficients only if their normal forms vanish. These basis elements have distinct pole orders \(2a\) and \(2a+3\). Reducing a polynomial in \(x\) by the monic grid polynomial does not raise its pole order. Consequently the vector obtained by evaluating \(hz\) lies in the masked tensor space

\[
 \mathcal M=\sum_{|J'|\le K}\ \bigotimes_{i\in J'}\overline{\mathbb F_p}^{\,C}
                        \otimes\bigotimes_{i\notin J'} L_i.
\]

Every nonzero vector of \(\mathcal M\) has support at least \(\theta^{r-K}\). In its normal tensor representation pick the lexicographically leading pole-order sequence \((\nu_1,\ldots,\nu_r)\). On a fibre where the leading coefficient in the first variable is nonzero, the restriction is a nonzero normal function and has at least \(\max(1,2N-\nu_1)\) nonzero evaluations. It is nonzero on the grid because the normal basis is independent, and the pole count supplies the second bound. Inducting on the leading coefficient gives at least \(\prod_i\max(1,2N-\nu_i)\) nonzero evaluations. At least \(r-K\) of the leading basis factors have \(\nu_i\le\tau_i\), which gives the claim.

The annihilator of \(\mathcal M\) is spanned by tensor probes that apply an element of \(L_i^\perp\) on each of \(K+1\) selected axes and evaluation at one point on every other axis. This follows by taking a direct complement to \(L_i\) on each axis and splitting the tensor product. Each \(L_i^\perp\) is spanned by linear dependencies on at most \(\dim L_i+1\) evaluation points. To construct such a spanning family, choose a column basis for a matrix of the evaluations and express each nonbasis column by the basis columns. Such a tensor probe has support at most \(M\).

## Laurent support and target count

For each good tuple \(\mathbf P\), the polynomial \(f_{\mathbf P}(t)\) has at most two finite roots, each simple. When the two input abscissae differ, the two roots are \(x(S_{r-1}+P_r)\) and \(x(S_{r-1}-P_r)\). Equality of those roots would force one input point to be rational two-torsion. When the two input abscissae agree, the quadratic term vanishes and the linear coefficient is \(-4y(P_r)^2\ne0\). This case gives the finite root for doubling. Thus all roots are in \(x(rC\setminus\{O\})\). Conversely, every nonzero sum of \(r\) members of \(C\) can be ordered so that all nonempty prefixes are nonzero. To see this, choose a last summand different from the current nonzero total and apply induction. When at least two summands remain, if each equals the current total, the total is killed by one less than the number of summands, which is impossible since that number is less than \(q_E\). Every such sum then supplies a root at a good tuple.

Let \(v(t)\) be the vector with entries \(h(\mathbf P)/f_{\mathbf P}(t)\) at good tuples and zero at bad ones. Its residues at the \(J\) target abscissae are nonzero. The sum of their support sizes is at most \(2(2N)^r\), by charging at most two simple poles per tuple. The assumed inequality gives a nonzero residue of support less than \(\theta^{r-K}\), which cannot belong to \(\mathcal M\). If every tensor probe annihilating \(\mathcal M\) vanished identically on \(v(t)\), all residues would belong to \(\mathcal M\). Thus one of the probes above gives a nonzero scalar rational function. Clearing the terminal denominator at each of its at most \(M\) good tuples yields a nonzero numerator of degree at most \(2M\).

At a target outside the sumset, the denominators are nonzero. If a masked witness for \(1\) exists, its cleared evaluation must equal \(v(t)\) on every good tuple by the terminal equation, and both vectors vanish on bad tuples by the spare prefix order. The probe must then vanish. This proves the claimed exception bound.

With \(K\) near \(r/2\), \(H\) near \(N/2\), and each \(B_j\) of order \(N/(20r^2)\), the spare unit still gives \(\theta\) of order \(N\) for \(N\gg r^2\). The prerequisite on \(J\) is then of order \(\exp(O(r))N^K\). The result supplies a deterministic obstruction in a specified witness rectangle, including for fixed grids for which the geometric determinant specialization is unavailable. To infer a capped polynomial-calculus bound for the chain one still needs to show that legal derivations have representatives in that rectangle. A total-degree cap on a row does not by itself supply the auxiliary exponent bounds, and the probe does not establish them.
