> Excerpt from `semaev-dynamic-row-provenance.md`, lines 1–77.

# Target-degree bounds for Semaev relation output by rank tests

Let \(E/\mathbb F_p\) have odd prime order \(q_E\), with \(p>3\), and let \(B\) be a shared grid of \(N\) nonidentity rational abscissae. A target \(t\) is the abscissa of an independent uniform nonidentity rational point \(T\). A successful output is a tuple of \(r\ge3\) factor-base indices whose abscissae admit rational lifts summing to \(T\) up to sign. Repeated indices are allowed. Write \(J(B)\) for the number of rational target abscissae on which some such output exists, and let \(H\) be that event for the sampled target.

## The online rank bound

Fix \(B\) and any preprocessing independent of \(t\). A solver may adaptively ask for the rank of a matrix with entries in \(\mathbb F_p[t]\). The next matrix and the final output indices are determined by the answers and by the preprocessing. Include any scalar zero test as the rank of a one-entry matrix. Run the program symbolically at an indeterminate \(t\), taking ranks over \(\mathbb F_p(t)\), and suppose this generic execution terminates. For every matrix of positive generic rank, choose any nonzero maximal-rank minor on that execution. Let \(L(B)\) be the sum of their degrees in \(t\). A single polynomial certificate for multiple rank queries may be charged once if its nonvanishing implies all the generic rank answers.

On fixed \(B\) with \(J(B)>0\), the conditional success bound is

\[
 \Pr(\text{successful output}\mid B,H)
 \le \min\left(1,\frac{L(B)+2^{r-1}}{J(B)}\right).
\]

Indeed, a matrix cannot have larger rank at a specialization than at an indeterminate. If the chosen minor is nonzero at the specialization, it certifies that the rank is unchanged. The product of the selected minors has at most \(L(B)\) roots over \(\mathbb F_p\). By induction along the adaptive execution, all other targets follow the same generic path. The path outputs a fixed tuple of grid indices, which gives at most \(2^{r-1}\) target abscissae, since globally negating the \(r\) lift signs preserves the target abscissa. This argument also applies if the path returns no tuple. Rational entries are allowed with denominator roots added to the certificate. Random algorithms obey the averaged bound by conditioning on their coins. A bounded-work algorithm can be truncated to ensure termination of the symbolic execution.

This estimate extends to returning rational functions \(z_1(t),\ldots,z_r(t)\) as purported grid labels on the generic path. If each function is identically a grid label, the same target count applies. Otherwise, choose one function \(z=a/b\) that is not identically any grid label. Off tracked poles, one of the nonzero polynomials \(a-cb\) for \(c\in B\) must vanish for success. Thus the bound holds with \(2^{r-1}\) replaced, if necessary, by \(N\max(\deg a,\deg b)\). For a uniquely determined coordinate of a linear system on the generic path, Cramer's rule supplies such a numerator and denominator from polynomial minors.

For a uniformly sampled grid, order its labels and independently orient their lifts \(P_1,\ldots,P_N\). Let \(M_r=2^r\binom Nr\), assume \(r^2=o(q_E)\) and \(M_r/(q_E-1)=O(1)\), and let \(Z\) count signed distinct supports whose sum is \(T\). Any list of at most \(2r\) of the oriented lifts has the law of independent cyclic-group points conditioned to be nonzero and distinct up to sign. The conditioning probability is \(1-O(r^2/q_E)\). A nontrivial linear equation with coefficients \(\pm1,\pm2\) in this list has probability \(O(1/q_E)\), by solving for a point with a nonzero coefficient before conditioning. Thus \(\mathbb E Z=(1-O(1/q_E))M_r/(q_E-1)\). For distinct signed supports, equality of their sums has probability \(O(1/q_E)\), and matching the independent nonzero target adds a factor at most \(1/(q_E-1)\). Hence \(\mathbb E[Z(Z-1)]=O((M_r/q_E)^2)\). Cauchy–Schwarz gives \(\Pr(H)\ge\Pr(Z>0)\gtrsim M_r/q_E\), so \(\mathbb E_B J(B)\gtrsim M_r\). These estimates also allow fixed \(r\ge3\) with \(N\asymp q_E^{1/r}\), independently of the grid size in the last-fall theorem.

Since the rational target is uniform on \((q_E-1)/2\) abscissae, the joint guarantee for index outputs is

\[
 \Pr(\text{successful output}\mid H)
 \le \frac{\mathbb E_B L(B)+2^{r-1}}{\mathbb E_B J(B)}
 =O\left(\frac{\mathbb E_B L(B)+2^{r-1}}{M_r}\right).
\]

The expectation also includes coins for a randomized solver. When \(\binom Nr\to\infty\), constant success probability conditional on a relation requires average target-degree budget \(\Omega(M_r)\). At balanced density \(M_r/(q_E-1)=\Theta(1)\) this is \(\Omega(p)\). An amortized relation collection argument would additionally require tracking any preprocessing that depends on previous targets.

If the solver takes the whole point \(T\) rather than its abscissa, run the symbolic path over \(\mathbb F_p(E)\). Charge a nonzero minor by the degree of its pole divisor, along with any poles where the queried entries are undefined. A rational function on a projective curve has at most its pole degree many distinct zeros. The same proof now counts target points, and a fixed tuple yields at most \(2^r\) such points. The denominator for fixed \(B\) is \(2J(B)\). Polynomial entries in \(x(T),y(T)\) have poles only at \(O\), with pole order bounded by their weighted degree for weights two and three, respectively. In particular a raw terminal chain row has target pole order at most four, giving the same asymptotic paid-row bounds with full-point input.

## Paid rows and shared linear derivations

For the [ternary chain](semaev-chain-coefficient-test.md), the grid equations and all but the last chain source are independent of \(t\). Each coefficient of the last row \(F_r=S_3(u_{r-1},x_r,t)\) has degree at most two in \(t\). The same holds for any literal monomial multiple of that row, including after reduction by fixed monic grid equations. Thus a minor containing \(h\) possibly target-dependent literal rows has target degree at most \(2h\). Arbitrarily many additional target-independent rows do not raise this bound. For the direct encoding, the corresponding coefficient bound is \(d=2^{r-1}\).

In the nested paid-row model, append raw rows one at a time and allow the solver to observe the rank of the full growing row set after each append. It may keep and reuse any row basis in implementing these queries. On the symbolic execution, greedily keep a newly appended row exactly when it increases rank. A single nonzero maximal minor on those kept rows certifies the whole rank history. At a specialization where the minor survives, each subset of the kept rows is independent, so each prefix attains its generic rank. This proves a lower bound of \(\Omega(M_r)\) on the average number of target-bearing terminal rows paid on the generic path by any such chain solver with constant success conditional on \(H\). In the direct encoding the corresponding bound is \(\Omega(M_r/d)\). It suffices to have a uniform budget bounding the generic path. The result also applies to nested arrays whose old rows are padded by zeros when new columns are allocated.

The same bounds hold for the expected number of paid target-bearing rows on the actual law conditional on \(H\). If this expected number is \(\mu\) and the solver succeeds with probability at least \(\eta>0\) conditional on \(H\), impose a uniform limit of \(\lceil 2\mu/\eta\rceil\) paid rows. Markov's inequality preserves at least \(\eta/2\) conditional success. Impose also an absolute instruction limit large enough to retain at least \(\eta/4\) conditional success while ensuring termination on the generic path. The bounded-path theorem then lower-bounds the uniform paid-row limit, and hence \(\mu\), by the same order of growth.

A rank-query template can also describe a sparse directed acyclic graph of linear row operations. An unknown source use is a scalar times the named input row. An internal vertex is an unknown row vector constrained to be a fixed sum of incoming vectors or their monomial multiples. Coordinate maps, projections and normal-form reductions on the fixed grid give target-independent linear matrices. High-degree coefficient constraints can enforce legality of a multiplication before any reduction. A vertex may share the same unknown vector with several later vertices. These constraints form a polynomial matrix in which the source-incidence equations are the only target-dependent rows for the chain. Existence of a row with a prescribed normalized readout, such as a designated coefficient equal to one, is a consistency query on this matrix. Ranks of the matrix and its augmentation detect consistency. Each generic certificate charges only the degrees of the rows it uses. If a sequence of such queries maintains nested coefficient and augmented matrices, one final generic minor in each matrix suffices by the prefix argument. For arbitrary queries the sum of their certifying minor degrees is the budget.

This covers reuse of a shared unknown row vector through fixed linear operations. A request to multiply two unknown scalar coefficients, or to multiply an unknown row vector by an independently unknown scalar, is bilinear. It is not a linear template with the same data. Independently using an unknown row from the same earlier family in two places can be modeled with independent copies of its template. That costs the incidences in both copies. The theorem does not show that arbitrary proof search or ordinary sparse Gaussian solving always comes with an inexpensive polynomial template.

## Optional uniform-grid parameter bound

For joint rank provenance in the ordered grid labels, assume in addition \(N^2=o(q_E)\) and \(r^2=o(N)\). Write the algebraic parameters as \(X_1,\ldots,X_N,t\) and put \(d=2^{r-1}\). For a polynomial test \(G\ne0\), let \(b_i=\deg_{X_i}G\) and \(b_t=\deg_tG\). Plant a uniform signed distinct support \(I\) by drawing the oriented lifts and setting \(T\) to the indicated sum. If the sum is zero, redraw the lifts and the signed support. This is the size-biased law of \((B,T)\) with weight \(Z\). Each fixed signed support has the same zero-sum probability.

For a given support \(I\), the map from the \(N\) independently varying elliptic points to \((X_1,\ldots,X_N,t)\), with \(t\) the abscissa of their signed sum on \(I\), has image dense in the hypersurface \(S_{r+1}(X_I,t)=0\). The signed-sum criterion gives the image, and its closure is irreducible as the image of the product of curves. Over generic \(X_I\), the \(d\) different signed-sum abscissae give distinct simple roots, so \(S_{r+1}(X_I,t)\) defines the reduced hypersurface. Reorienting the elliptic-point arguments proves that all signs on \(I\) give the same closure. Two different supports give distinct factors, since the variable sets differ. Therefore the chance that \(G\) vanishes identically on the planted parameter image is at most

\[
 \frac{b_t}{d\binom Nr}.
\]

On any other support, homogenize \(G\) in each abscissa at its individual degree and pull it back as a nonzero section on the product of curves. An elementary zero count for a section on \(E^N\) is the sum of its axis degrees divided by \(q_E\), on independent uniform rational points. To see this, restrict to fibres of the last coordinate. A nonzero restriction has at most that axis degree many zeros. To bound the fibres where the restriction vanishes identically, choose one last-coordinate point over the algebraic closure whose restriction to the other coordinates is a nonzero section and induct. This uses the degree bound on zeros of a section of a line bundle on a smooth projective curve and works even when the chosen point and the section are defined over an extension.

On the planted parameter space one may replace a chosen active point \(P_i\) by the target point \(T\), using the signed relation to solve for \(P_i\). This is an automorphism between the two parametrizing products of elliptic curves and preserves the uniform law before conditioning. Choose the active index minimizing \(b_i\). The sum of slice degrees in these new coordinates is

\[
 2\left(\sum_i b_i+b_t+(r-1)\min_{i\in I} b_i\right)
 \le 2\left(2\sum_i b_i+b_t\right).
\]

Conditioning on the nonzero and distinct-up-to-sign grid points and on \(T\ne O\) changes the bound by at most a constant factor, since these conditions have probability \(1-O(N^2/q_E)\). Thus a symbolic-path nonzero polynomial test fails after planting with probability at most its support-factor charge plus \(O((\sum_i b_i+b_t)/q_E)\). A union bound over certifying minors gives a joint symbolic-path bound. If no test fails, a fixed literal output tuple succeeds with planted probability at most \(1/\binom Nr+O(2^r/q_E)\). For a different support the signed equality with the planted sum is a nontrivial group equation before conditioning, for each of the at most \(2^r\) output sign choices. The same argument applies to a tuple with repetitions, because its coefficient vector cannot equal a distinct signed support of size \(r\), and coefficients of magnitude at most \(2r\) are invertible when nonzero in the group. The expected number of repeated-label feasible multisets is \(O((M_r/q_E)r^2/N)\) by counting the smaller label supports and matching the at most \(2^r\) signs for each. The size bias and \(\Pr(H)\gtrsim M_r/q_E\) then convert the planted upper bound to the success-conditioned law with a bounded multiplicative loss and an additional \(O(r^2/N)\) term. The one-variable online theorem gives the stronger charge when preprocessing on the grid is unrestricted.

## Why unrestricted sparse replay needs a different argument

The terminal row itself gives an obstruction to bounding symbolic provenance by the number of row operations. Write \(U=u_{r-1}\), \(X=x_r\). The leading face in \(X\) is \([X^2]F_r=(U-t)^2\). In particular \([U^2X^2]F_r=1\) and \([UX^2]F_r=-2t\). If a row operation may read any coefficient and use it as a scalar multiplier, start with \(tF_r\) by extracting \(-2t\). A row \(t^aF_r\) has coefficient \(t^a\) at \(U^2X^2\), so rescaling it by that coefficient doubles the exponent. One scaling by the stored scalar \(t\) adds one to the exponent. Repeated squaring and addition of the bits of \(p\) build the row

\[
 (t^p-t)F_r
\]

in \(O(\log p)\) sparse scalar row operations, at a polynomial degree cap of four in the solving variables. Its rank is one over \(\mathbb F_p(t)\) and zero at every finite-field target. Any nonzero polynomial certifying that no rank change occurs outside its root set must have degree at least \(p\) for this execution. The degree of \(t^p-t\) here measures genuine finite-field exceptional points. A provenance bound based on multiplying the terminal source's target degree by the number of paid operations therefore fails even in the actual Semaev source. This test alone provides no relation.

The online theorem bounds full-rank and linear-template methods with a charged algebraic target interface, including methods that reuse rows. An arbitrary relation solver can calculate with or index by the field representation of the target, use unrestricted target-dependent scalars, return nonlinear algebraic outputs, or use a different relation search altogether. Extending the work lower bound to those operations requires a resource that controls which useful target sets a short computation can distinguish even after finite-field scalar arithmetic.
