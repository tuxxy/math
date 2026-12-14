# Compiled relation selectors and off-grid extraction

A shared quotient circuit can represent the indicator of the relation set using repeated squaring. This note identifies two costs that representation leaves open. A selector compiled to work across targets has high separation rank even if it keeps only one witness per successful target. Evaluating the canonical grid normal form away from the grid is already sufficient to extract a witness on typical successful samples. See the [shared quotient circuits](semaev-quotient-circuits.md) and [witness extraction](semaev-krylov-witness.md) notes for the two underlying models.

## Rank of a selector compiled across targets

Let \(\mathcal T\subseteq\mathbb F_p\) be a set of target abscissae and let \(\mathcal P\) be a fixed set of path states. In the sparse ternary chain, take \(\mathcal P\) to be the finite forward paths satisfying the grid equations and all but the last ternary source. The last label \(X_r\) is allowed to range independently over the grid. A fixed state \(\beta\) is a valid witness for \(t\) exactly when

\[
F_\beta(t)=S_3(u_{r-1}(\beta),X_r(\beta),t)=0.
\]

On a rational grid in an odd prime order subgroup, \(F_\beta\) is a nonzero polynomial of degree at most two. If the two input abscissae differ its quadratic coefficient is their squared difference. If they agree its linear coefficient is \(-4y^2\ne0\). For the direct encoding take \(\mathcal P=B^r\) and \(F_\beta(t)=S_{r+1}(\beta,t)\), which is nonzero and has degree at most \(2^{r-1}\). In either case let \(d\) bound the number of targets in \(\mathcal T\) for which any one state is a valid witness.

Fix a function \(K(t,\beta)\) with values in \(\mathbb F_p\). On a set \(\mathcal H\subseteq\mathcal T\) of successful targets, suppose each row of \(K\) is nonzero and every nonzero entry is a valid witness. The definition permits a single nonzero entry per successful row, arbitrary nonzero weights, and arbitrary behavior outside \(\mathcal H\). In particular a selector that presents a singleton candidate can be wrong outside \(\mathcal H\) and checked by an independent verifier.

**Rank bound.** The evaluation matrix \(K|_{\mathcal H\times\mathcal P}\) has rank at least \(|\mathcal H|/d\). Choose a basis among its columns. Every basis column is supported on at most \(d\) rows. If a row vanishes on all basis columns it vanishes on all columns, contrary to its membership in \(\mathcal H\). The basis supports therefore cover at least \(|\mathcal H|\) rows, proving the bound.

The [Lean check](SemaevSelectorRank.lean) establishes this finite rank inequality and its consequence for a matrix factorization through a bounded number of coordinates.

Suppose the selector is represented by a read-once oblivious algebraic branching program in the original and auxiliary path variables and the one target variable \(t\). No variable order or individual degree bound is imposed. If the widths just before and after the \(t\)-layer are \(w_-,w_+\), the selector has the form

\[
K(t,\beta)=\sum_{a=1}^{w_-}\sum_{b=1}^{w_+}
             L_a(\beta)\,M_{ab}(t)\,R_b(\beta).
\]

Each term has separation rank at most one across the target and the path coordinates, whether or not the evaluations of the path coordinates are independent. If the target layer has \(e_t\) nonzero entries, then

\[
w_- w_+\ge |\mathcal H|/d,\qquad
e_t\ge|\mathcal H|/d.
\]

Thus a single program of width \(w\) satisfies \(w\ge \sqrt{|\mathcal H|/d}\) in every variable order. If \(t\) is first or last, the required width is at least \(|\mathcal H|/d\). The explicit edge count of the target layer has the linear lower bound in every order. This last assertion charges the listed edges of a branching program. It does not charge an implicit procedure for answering a query about an edge as if all edges had been listed. The same product bound holds for a tensor train, by separating the single target core from the others.

One can compile a menu of programs with arbitrary branch predicates. For a program \(\ell\), restrict the matrix to targets that select \(\ell\) and are successfully decoded there. These are row restrictions, so the same bounds apply separately even when the program is undefined or incorrect on targets assigned to another branch. If the menu covers \(Y\) successful targets, then

\[
Y\le d\sum_\ell w_\ell^2,\qquad Y\le d\sum_\ell e_{t,\ell}.
\]

The same statements apply to a randomized compiler after fixing its target-independent random tape. For a uniform target in \(\mathcal T\), success probability is at most \(\min(1,dW^2/|\mathcal T|)\) when \(W\) bounds the sum of widths across the menu. If widths vary with the tape, averaging and \(\min(1,x^2)\le x\) bound success by \(\sqrt{d/|\mathcal T|}\,\mathbb E[W]\).

On the balanced rational shared-grid law, \(|\mathcal T|=(q-1)/2\) for the full rational group of odd prime order \(q\), and the [first and second moment estimate](semaev-rational-hit-moments.md) gives joint hit probability bounded away from zero. On any fixed grid with \(q^{1-o(1)}\) successful target abscissae, an uncapped compiled selector needs width at least \(q^{1/2-o(1)}\) and explicit target-layer size at least \(q^{1-o(1)}\), for the sparse or direct encoding. The assertion is conditional on the fixed grid's coverage. Averaging the rank inequality also gives the width threshold for constant joint success over the grid, compiler tape, and target.

This concerns a target-uniform representation of a vector supported on witnesses. A solver may instead build a different representation after reading \(t\), return a tuple without building a supported vector, or use ordinary componentwise circuit operations. In particular \(1-F(t)^{p-1}\) is the witness indicator in the split quotient using \(O(\log p)\) shared gates beyond the source circuit. Once a singleton witness is known, the product of its coordinate selectors has width one on a fixed target. Neither observation extracts a witness from the indicator. For a different restricted representation, suppose the compiled indicator is computed by a rational formula whose target inputs have numerator and denominator degrees at most \(a\). Fix any successful state and apply the degree bound \(\max(\deg P,\deg Q)\le a\) times the number of target leaves for the resulting quotient \(P/Q\). If the formula gives a correct selector on all successful target rows, the nonzero numerator has at least \(Y-d\) distinct zeros there. This yields \((Y-d)/a\) target leaves. Sharing in the formula can invalidate this degree charge.

## Off-grid evaluation of the canonical form

Let \(B\subset\mathbb F_p\), \(|B|=N\), and \(g(U)=\prod_{b\in B}(U-b)\). Fix a target with a solution. Let \(P\) be the canonical representative of the grid indicator \(1-S_{r+1}(X,t)^{p-1}\), with degree less than \(N\) in each original variable. Thus \(P=1\) at grid solutions and \(P=0\) elsewhere on \(B^r\). An oracle in this section evaluates this reduced polynomial also on arguments outside \(B^r\).

For comparison, if an indicator has support consisting of one ordered tuple \(\beta\), its canonical form is \(c\prod_{i=1}^r L_{\beta_i}(X_i)\), where \(c\ne0\) and \(L_u(U)=g(U)/((U-u)g'(u))\). For distinct \(a,b\) outside \(B\), evaluate the indicator at \((a,\ldots,a)\) and at each of the \(r\) points obtained by replacing one \(a\) by \(b\). The ratio in coordinate \(i\), multiplied by \(g(a)/g(b)\), is \(z_i=(a-\beta_i)/(b-\beta_i)\). It gives \(\beta_i=(a-z_ib)/(1-z_i)\). All denominators are nonzero.

For the symmetric relation indicator, let \(U\subseteq B\) be the set of all labels used by at least one relation. Each label in \(U\) appears in the first position of a grid solution by permutation symmetry. Set \(C_u(X_2,\ldots,X_r)=P(u,X_2,\ldots,X_r)\). For \(u\in U\), this is a nonzero polynomial of total degree at most \((r-1)(N-1)\). For \(u\notin U\) it vanishes on the whole grid and hence vanishes identically by interpolation. Choose \(\alpha_2,\ldots,\alpha_r\) independently and uniformly in \(\mathbb F_p\setminus B\). With probability at least

\[
1-\frac{|U|(r-1)(N-1)}{p-N},
\]

all \(C_u(\alpha)\) for \(u\in U\) are nonzero, by the polynomial zero bound on a product set. The univariate Lagrange expansion now gives

\[
\frac{P(z,\alpha)}{g(z)}
=\sum_{u\in U}\frac{C_u(\alpha)}{g'(u)(z-u)}.
\]

The right side has reduced denominator exactly \(H(z)=\prod_{u\in U}(z-u)\), after making it monic, since every residue is nonzero. Its numerator has degree less than \(|U|\). If \(D\) bounds \(|U|\), evaluate at \(2D\) distinct \(z\) outside \(B\). The samples determine the rational function under numerator degree \(<D\) and denominator degree \(\le D\). Indeed, solve the linear equations obtained by clearing denominators against the samples. Comparing any nonzero solution pair to the actual pair gives a polynomial of degree at most \(2D-1\) vanishing on all \(2D\) points. The sampled points are not poles of the actual function. Cancel common factors in the resulting pair and scan \(B\) for roots of the denominator. This recovers \(U\).

If there are at most \(K\) solution multisets, one may take \(D=rK\). On the rational shared-grid law at bounded density \(\lambda=O(1)\), the [moment estimates](semaev-rational-hit-moments.md) bound the expected number of solution multisets by \(O(\lambda)\) and the probability of a hit by \(\Omega(\lambda)\) from below. Hence conditional on a hit, there are at most \(r\) solution multisets except with probability \(O(1/r)\). Use \(D=r^2\). The additional anchor failure probability is \(O(r^3N/(p-N))\), and there are enough off-grid sampling points in the growing regime. With \(U\) recovered, enumerate signed ordered tuples from \(U\) and test the sum in the group. When \(N=r2^{r-1}\) and \(q\asymp p\), this uses at most \((2r^2)^r=\exp(O(r\log r))=q^{o(1)}\) trials. Thus a subpower-cost oracle for off-grid evaluations of the canonical form would suffice for subpower-cost first-witness extraction on typical successful samples, including those with several solution multisets. The argument does not require independence between the selected target and its own relation set.

The oracle is stronger than evaluating a circuit representative of the quotient element. Two circuit representatives agree on \(B^r\) and can differ at every anchor used here. The canonical evaluation is the weighted sum of all on-grid values with tensor-product Lagrange weights. The [on-grid oracle lower bound](semaev-quotient-circuits.md) and the extraction result above therefore concern different operations. The cost of evaluating that canonical form from a small shared quotient circuit is unresolved.
