# A deterministic obstruction for structured Semaev factor bases

The [direct support invariant](semaev-relation-collection.md) applies to every distinct grid. The earlier probability argument used random labels to show a readout was nonzero. We replace that step by a condition on the number of targets the factor base represents. This gives a work bound for arbitrary structured grids, including grids chosen adaptively before a fresh target and grids chosen by the discrete outcomes of the [affine transcript model](index-calculus-affine-transcript.md).

## Detecting an unmasked reciprocal by a sparse fibre

Let \(B\subset\mathbb F_p\) have size \(N\), let \(1\le H<N\), and use the normal representatives with individual degree less than \(N\) on \(B^k\). A representative is masked when each monomial has at most \(K<k\) exponents at least \(H\). Let \(P_\beta(t)\ne0\) be a polynomial of degree at most \(d\) at each \(\beta\in B^k\). Suppose there are \(Y\) different finite target values \(t\) for which at least one of the \(P_\beta(t)\) vanishes. We can count targets in any extension field containing \(B\).

**Lemma.** If

\[
 Y>\frac{dN^k}{(N-H+1)^{k-K}},
\tag{1}
\]

there is a test with \(K+1\) axes, \(H+1\) nodes on each tested axis, and one fixed label on each exterior axis, with the following property. Outside at most \(2d(H+1)^{K+1}\) target values, no masked polynomial agrees with \(1/P_\beta(t)\) on that test grid.

**Proof.** By the leading-monomial footprint bound, a nonzero normal polynomial with leading exponents \(e_1,\ldots,e_k\) has at least \(\prod_i(N-e_i)\) nonzero evaluations on the grid. For the lexicographic order this follows by successively expanding in one variable, applying the univariate root bound on the fibres where its top coefficient evaluates nonzero, and inducting on that coefficient. In particular every nonzero masked representative has at least \((N-H+1)^{k-K}\) nonzero evaluations. [Geil, On multivariate polynomials with many roots over a finite grid](https://doi.org/10.1142/S021949882150136X)

The total incidence count between grid tuples and targets is at most \(dN^k\). Choose a target \(t_*\) with a nonempty vanishing fibre of cardinality less than \((N-H+1)^{k-K}\), using (1). Interpolate the reciprocal values over the function field in \(t\), and denote the normal representative by \(R(t,X)\). Let \(v\ge1\) be the largest order of vanishing of the \(P_\beta\) at \(t_*\). The value of \((t-t_*)^v R(t,X)\) at \(t_*\) is well defined, nonzero, and supported on the tuples of maximal pole order, all in that fibre. This follows by coordinatewise specialization in the split grid algebra, whose Lagrange basis has coefficients independent of \(t\). If the generic reciprocal were masked, that specialization would also be masked, contradicting the footprint bound.

For each coordinate, fix \(H\) anchor nodes. For each of the \(N-H\) other nodes, take the top interpolating coefficient functional on the anchors and that node. These functionals kill the subspace of polynomials of degree less than \(H\). They are independent by testing functions supported at each individual nonanchor node. Hence they form a basis for its annihilator. Tensor products of these functionals on \(K+1\) axes, with evaluation at grid points on the other axes, detect every nonmasked normal polynomial: project to the degree-at-least-\(H\) coordinates on a set of \(K+1\) high axes of a term, and use dual bases on that projection. Choose one such test with nonzero read on \(R(t,X)\).

Write the read as \(\sum_\beta c_\beta/P_\beta(t)\) over the test grid of cardinality \(M=(H+1)^{K+1}\). With common denominator \(\prod_\beta P_\beta(t)\), the numerator is nonzero and of degree at most \(d(M-1)\). The combined roots of that numerator and the denominator number at most \(2dM\). Away from them the read is defined and nonzero, whereas it kills every masked representative. This proves the claim without choosing a specific target with a unique signed decomposition. Repeated and ramified target roots are permitted.

The same residue vectors give a separate bound on the size of a fixed witness space. Suppose \(C\) is a target-independent linear subspace of grid functions over \(\mathbb F_p\) and the generic reciprocal belongs to \(C\otimes_{\mathbb F_p}\mathbb F_p(t)\). Each of the \(Y\) leading Laurent vectors lies in \(C\) after extending the field. A basis of \(C\) has \(\dim C\) grid coordinates on which its evaluation matrix has full rank. Projection onto those coordinates detects every nonzero vector of \(C\). Hence for each of the \(Y\) targets, at least one of the corresponding \(\dim C\) coordinate polynomials has a root there. Each has degree at most \(d\), so \(\dim C\ge Y/d\). In particular the reciprocal on the full \(r\)-summand grid of a high-yield base has at least \((|rA|-1)/(2d_r)\) distinct normal monomials over the target function field. That is a bound for an explicit generic multiplier or a fixed linear space containing it. Derivations can obtain such a multiplier implicitly, and specialization can reduce its support.

## Refutations and small-support derived rows for an arbitrary rational factor base

Let \(G\le E(\mathbb F_p)\) be a subgroup of odd prime order \(q\), let \(p>3\), and take \(B\subset x(G\setminus\{O\})\). Let \(A\subset G\setminus\{O\}\) be the two rational lifts of every label of \(B\). For \(j\ge1\) let \(jA\) denote all sums of \(j\) points of \(A\), allowing repetitions. Use \(d_m=2^{m-1}\) for the individual degree of the \(m\)-summand source. For the support invariant, take \(N\) even,

\[
 1\le\ell\le\lceil m/2\rceil,\quad K=\ell-1,\quad
 H_m=N/2-2d_m+1,\quad D_m=\ell(N/2-d_m),
\tag{2}
\]

with \(1\le H_m<N\). The mask proof holds for these parameters as given in the [direct analysis](semaev-relation-collection.md#uniform-refutation-obstruction-for-individual-restrictions). Every derivable row at cap \(D_m-1\) has a normal multiplier masked at threshold \(H_m\).

Fix a set \(J\) of \(j\le b\) live axes and assign its labels \(\alpha\in B^J\). Put \(k=m-j\) and assume \(k\ge\ell\). Restrict the source \(S_{m+1}(X,t)\) to the section \(X_J=\alpha\). For every choice of the other grid labels the polynomial in \(t\) is nonzero, of degree at most \(d_m\). The signed-sum characterization gives only finitely many possible abscissae, including for repeated labels. If \(U\) is any sum of fixed lifts of \(\alpha\), every affine abscissa in \(U+kA\) is a target at which this section has a vanishing tuple. There are at least \((|kA|-1)/2\) such abscissae. Thus the lemma applies whenever

\[
\frac{|kA|-1}{2}>\frac{d_m N^k}{(N-H_m+1)^{k-K}}.
\tag{3}
\]

For each section satisfying this inequality choose one test and its exceptional roots. Union them for all \((J,\alpha)\) with \(|J|\le b\), and take their inverse images in \(G\) under \(x\), adding \(O\). The resulting exceptional set has size at most

\[
 1+4\,2^m N^b d_m(H_m+1)^\ell.
\tag{4}
\]

For any target outside this set, a derivable row cannot have a nonzero grid normal form supported on at most \(b\) axes. Otherwise choose \(\alpha\) where that normal form has a nonzero value \(c\). On the corresponding section the masked multiplier specializes to a masked polynomial, since substituting constants cannot add high exponents. On the chosen test it agrees with \(c/S_{m+1}\). The nonzero read times \(c\) contradicts the masked witness. This also covers a refutation, by taking \(J=\varnothing\) and \(c=1\).

The obstruction applies to a branch of the original \(r\)-summand system assigning \(r-m\) variables in \(B\). Fix arbitrary lifts of those labels and subtract their sum from the original point target. For a shifted target \(T'\ne O\), the smaller source divides the restricted original one by the [direct restriction lemma](semaev-relation-collection.md#uniform-refutation-obstruction-for-individual-restrictions). The lemma uses only the signed-sum hypersurface and \(2T'\ne O\), which holds in \(G\). Thus a capped proof on the branch transfers to the smaller source at cap at most \(\max(D,N,r2^{r-1})\), including specialization of any legal derivation at its ancestors. When that cap is below \(D_m\), the exceptional set for a fixed branch is just a translate of (4), with at most one extra point if the original target is \(O\).

## High yield forces the obstruction at every shallow branch

Assume \(r\to\infty\), \(N\) even, \(N/2^{r-1}\to\infty\), \(r\log N\le C\log q\) for a fixed \(C>0\), \(D=o(rN)\), and \(b=o(r)\). This includes \(N=r2^{r-1}\) and the near-balanced regime from the earlier work. Take \(\ell=\lfloor\max(D,N,r2^{r-1})/(N/2-2^{r-1})\rfloor+1=o(r)\). Choose

\[
 m_0=b+\max\left(2\ell+1,\left\lceil 16(C+1)(\ell+2)\right\rceil\right)=o(r).
\]

For \(m\ge m_0\) and \(j\le b\), (2) is admissible and \(D_m>\max(D,N,r2^{r-1})\). Suppose \(B\) has high yield in the sense \(|rA|>\sqrt q\). For \(1\le k\le r\), write \(r\) as blocks of size \(k\) and a possible remainder. Translating the remainder sumset into \(kA\) gives \(|rA|\le |kA|^{\lceil r/k\rceil}\). Consequently

\[
 \log |kA|\ \ge\ \frac{k}{4r}\log q\ \ge\ \frac{k}{4C}\log N.
\]

At \(k=m-j\ge m_0-b\) this exceeds \((K+3)\log N\) by a fixed positive multiple of \(\log N\). By \(N-H_m+1\ge N/2\), the right-hand side of (3) is at most \(2^{m+k}N^K\le N^{K+2}\) for large \(r\). Thus (3) holds for every section of every live arity through the frontier at depth \(r-m_0\). The bound (4) is \(q^{o(1)}\) uniformly in all those arities and in the choice of \(B\), since \(b,\ell=o(r)\) and \(r\log N=O(\log q)\). In particular a fixed shallow branch can admit one of the specified capped derivations for only \(q^{o(1)}\) original group targets. A frontier box has only \(N^{m_0}=q^{o(1)}\) complete tuples and thus represents at most \(2^rN^{m_0}=q^{o(1)}\) targets.

## Structured bases in ordered relation search

Take the [ordered branch-and-prune model](semaev-relation-collection.md#ordered-search-with-early-success-and-target-reuse), with arbitrary dynamic row reuse in its capped derivations and the optional changes of local order certified by a nonzero normal form on at most \(b\) axes. Set the frontier depth to \(r-m_0\). Before each conditionally uniform target draw the collector may choose any rational factor base of the prescribed size and any ordered tree, based on the entire previous history. It can even prepare a menu of \(q^{o(1)}\) such base/tree pairs and choose among them after seeing the target. Each fresh draw and each entered frontier box costs at least one unit. Arbitrary search is allowed within entered boxes, along with abandonment and reuse across attempts.

**Theorem.** Under the stated parameter law, the probability of finding a rational relation within total work \(W\ge1\) is at most

\[
 q^{o(1)}\left(\frac W{\sqrt q}+\frac{W^2}{q}\right).
\tag{5}
\]

If a chosen base has \(|rA|\le\sqrt q\), a uniform target admits any relation with probability at most \(q^{-1/2}\). For a high-yield base/tree pair fixed in the preceding history, follow its committed order. Before the first certified departure, at most the first \(W+1\) frontier boxes can be active. A skip needs a certificate valid at an ancestor of the first skipped box. A local reordering needs a certificate at a reached node having some unvisited descendant among those first boxes. Hence a first departure is covered by the fixed at most \((r+1)(W+1)\) ancestors of these boxes. Each permits a relevant certificate on at most \(q^{o(1)}\) target points. Without a departure any reported relation must lie within the first \(W+1\) boxes, each representing at most \(q^{o(1)}\) targets. This proves a uniform \(q^{-1+o(1)}W\) bound per high-yield candidate. Union over the allowed menu and at most \(W\) draws proves (5). This proof requires neither a random grid nor an assumption about the number of relations on a typical represented target.

## Combining deterministic grids with challenge-dependent targets

The fresh-target condition can also be dropped if the algorithm's outer control satisfies the [affine transcript model](index-calculus-affine-transcript.md) or its [mixed two-target version](semaev-adaptive-target-batches.md). Allow it to call the ordered search just analyzed on any affine target \(R+[a]H\), with a declared budget \(w\ge1\) charged to the outer computation. The call's factor base and tree are fixed along each discrete outer path, though that path can select arbitrary structured grids after target-dependent tests. The numerical labels of the selected grid must be fixed on the path. Inside the call allow all the earlier capped proof reuse and arbitrary per-box search. The call returns either a verified relation or one common failure/abort token. Its timing and internal data are not additional outputs. The kernel may compute at less than the declared work, but the outer algorithm neither reads its actual cost nor reuses internal numeric state through an uncharged interface.

Fix the outer random tape and follow the default transcript. For an affine target with \(a=0\) its value is fixed on that path, so a call can be answered exactly as a function of its fixed data. For \(a\ne0\) set the default to failure. The target is *unconditionally* uniform for that call on the fixed path, since multiplication by \(a\) is bijective. A success departing from the default therefore has probability at most \(q^{-1/2}\) for low yield and \(q^{-1+o(1)}(w+1)\) for high yield, by the proof of (5). Sum over the default path, using \(\sum w\le W\), and add the outer probe and group-collision exceptions. With subpower degree and inspection factors in the outer model the resulting bound is again of form (5). A fixed guess of the discrete logarithm away from all deviations adds at most \(1/q\). The same argument permits an additional \(o(\log q)\) bits of arbitrary discrete outer answers by enumerating their answer strings, as in the affine transcript proof.

This covers challenge-dependent target choice, structured fixed-label bases, and dynamic capped row reuse in one end-to-end lower bound. A factor point whose coordinates vary with \(H\) along a fixed path, arbitrary outputs of a sparse solver, and target-dependent branch jumps without a capped certificate remain outside the combined model.

## Large-prime residuals generated by group operations

The outer layer can also keep partial relations. Suppose any extra point outside the ordinary factor base is an affine register on the discrete path. This includes a single large-prime residual computed by subtracting a chosen factor-base sum from the target. It also permits several outside points if the other ones are already registered or supplied by the affine point operations. The path may use exact equality of those points or equality up to sign to merge labels. The latter is two point comparisons, so the same \(O(W^2/q)\) collision bound applies. Accepting residuals based on other coordinate information must use the permitted probes or the additional discrete-answer allowance.

Away from collisions, each partial relation is an identity of affine register functions. Write the labelled points as \(P_v=[c_v]G+[a_v]H\) on the path, with constants \(c_v\) that need not be known to the algorithm. A partial relation \(\sum_v k_vP_v=[u]G+[b]H\) which is an identity has \(\sum_v k_v a_v=b\) and \(\sum_v k_v c_v=u\). Any linear combination of such equations which eliminates every factor label therefore eliminates both the constant and the challenge coefficient. Thus one may freely combine and contract chains of these partial relations and use sparse linear algebra on them. A nontrivial extraction still requires a genuine unexpected group match, a verified full relation from one of the covered calls, or an exceptional coordinate decision. A proposed relation between affine registers that is not formally an identity matches at at most one secret and is counted if verified directly. This extension handles affine large-prime residuals and their matching stage. It assumes their construction and routing fit the stated outer interface.

## Complete dense elimination on structured grids

There is a separate extension for the complete dense-elimination model. Keep the balanced exponent scale \(r\log N=(1+o(1))\log q\) and take a frontier at depth \(s=\lfloor r/2\rfloor\). Choose \(\ell=o(r)\) with \(D_m>\max(N,rd_r)\) for \(m\ge r-s\), without imposing a cap on the algorithm. A shallow refutation at or above \(D_m\) would cost at least \(\binom{D_m+m}{m}\ge (N/(3r))^m\) under the dense charge. The right-hand side is at least \(q^{1/2-o(1)}\) for every \(m\ge r-s\). It cannot appear in a work budget smaller than that threshold. For a high-yield base, a lower-cap refutation has the exceptional set in (4) with \(b=0\). For any complete assignment there are at most \(2^r=q^{o(1)}\) possible shallow prefixes, each with a fixed set of assigned axes and labels. Averaging over the uniform target, the expected fraction of assignments in any exceptional shallow branch is \(q^{-1+o(1)}\). Markov's inequality bounds the chance that this fraction exceeds \(1/2\) by the same order. Any completed classification with fewer than \(N^s/2=q^{1/2-o(1)}\) charged frontier boxes would require this exceptional coverage, regardless of how its tree is chosen after seeing the target. For a low-yield base, the probability of reporting any relation remains at most \(q^{-1/2}\). These bounds transfer to the same fresh or affine target models above for a call that returns a relation only after completing classification.

The [Lean counting companion](SemaevStructuredFootprint.lean) checks the fibre root count, the sparse-fibre incidence inequality, the masked footprint product, and the support of the leading Laurent coefficient once each cell is split into its vanishing factor and its unit. The nonzero tensor readout and algorithmic arguments are given in the written proof.
