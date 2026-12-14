# Scalar inversions in parametric Semaev refutations

Fix an odd prime order subgroup \(G\) of a smooth short Weierstrass curve over \(\mathbb F_p\), with \(p>3\). Let \(B\subseteq x(G\setminus\{O\})\) have size \(N\), and let \(A\) be the two rational lifts of each label in \(B\). Use an indeterminate target abscissa \(t\). A parametric refutation is a derivation of \(1\) over \(\mathbb F_p(t)\) from the indicated Semaev equations and the monic grid equations. The derivation may reuse arbitrary rows and use arbitrary polynomial multipliers. There is no cap on degrees in the solving variables.

Keep track of the scalar operations that produce every coefficient used by the derivation. They may add, subtract, multiply, and invert nonzero rational functions of \(t\). The input coefficients and target-independent scalars have no finite poles. If the algorithm also receives scalar rational functions as advice, charge their finite poles. Count an inversion operand by the number of its distinct finite zeros over \(\overline{\mathbb F}_p\). This is bounded by the degree of the numerator in reduced form. The following bound is independent of the number of solving-variable monomials a row contains.

## The direct encoding

**Lemma.** In any such parametric refutation of \(S_{r+1}(X,t)=0\) over \(B^r\), the sum of the inversion charges and advice charges is at least

\[
Y=\left|\{x(T):T\in rA\setminus\{O\}\}\right|.
\]

**Proof.** Let \(\mathcal P\) be the union of the finite zeros of all inversion operands and all finite poles of the scalar advice. Addition and multiplication introduce no pole outside this set. Inverting a rational function introduces poles only at its zeros. Therefore every scalar used by the derivation is regular on the complement of \(\mathcal P\).

Work in the split grid quotient, and track a multiplier \(q\) of \(S_{r+1}\) for each row. Begin with multiplier one on the Semaev input and zero on the grid inputs. Apply each linear combination or polynomial multiplication also to the multiplier. Taking the normal representative uses only monic grid division with coefficients independent of \(t\), so all coefficients of these multipliers are regular outside \(\mathcal P\). This replay includes degree falls and reuse.

For the final row \(1\), every grid tuple \(\beta\in B^r\) satisfies

\[
q(t,\beta)=\frac1{S_{r+1}(\beta,t)}.
\]

The denominator on the right is a nonzero polynomial, since the finite signed sums of the fixed lifts give only finitely many roots. Every abscissa counted by \(Y\) is such a root for some \(\beta\), hence a finite pole of that coordinate of \(q\). It belongs to \(\mathcal P\). The sum of the charges is at least the cardinality of \(\mathcal P\), proving the claim.

In particular, when \(|rA|>\sqrt{|G|}\), the charge is \(\Omega(\sqrt{|G|})\). This conclusion concerns an unbounded-degree derivation of a parametric refutation, even if the multiplier is implicit. The [fixed reciprocal-space argument](semaev-structured-factor-bases.md) instead bounds the dimension of a fixed linear space that contains the multiplier.

## Parametric local separators

Suppose the final row has grid normal form \(R(t,X_J)\) on a set \(J\) of \(j\) original axes. Choose a section \(X_J=\alpha\) on which the resulting function \(h(t)=R(t,\alpha)\) is nonzero. Let \(U\) be the sum of any fixed rational lifts of \(\alpha\) and let \(Y_J\) count the finite abscissae of \(U+(r-j)A\). Then

\[
\text{inversion and advice charge}+\#\{t\in\overline{\mathbb F}_p:h(t)=0\}\ \ge\ Y_J.
\]

For every abscissa in this section's target set, choose a grid tuple on the section with that sum. If no scalar has a pole at its target, the entire proof specializes and the final row vanishes on the tuple. Thus the abscissa is a zero of \(h\) or belongs to the charged set. Equivalently, on the section the witness takes the value \(h(t)/S_{r+1}(\beta,t)\), which forces a pole wherever the source vanishes and \(h\) is regular and nonzero. For a fixed output polynomial independent of \(t\), the zero charge is zero. When \(j=o(r)\), \(\log N=O(\log |G|/r)\), and the base has \(|rA|>\sqrt{|G|}\), the inequality \(|rA|\le |(r-j)A|(2N)^j\) gives \(Y_J\ge |G|^{1/2-o(1)}\). This extends the obstruction to local parametric consequences without a cap on solving-variable degree.

## Sparse ternary-chain inputs

Use the affine ternary chain with sources \(F_2,\ldots,F_r\), where the last source is \(F_r=S_3(u_{r-1},X_r,t)\). There is no restriction on the degree of the auxiliary variables or on how often they are multiplied along a derivation. Let \(Y_{\mathrm{fin}}\) be the number of target abscissae represented by an oriented tuple in \(A^r\) whose successive running sums, including the total sum, avoid \(O\).

The same inversion charge is at least \(Y_{\mathrm{fin}}\). Track all the source multipliers, now without imposing a mask. On any such oriented tuple, set each auxiliary variable to the abscissa of its corresponding running sum. The grid equations and \(F_j\) for \(j<r\) vanish. The parametric identity becomes

\[
1=q_r(t,\beta,u)S_3(u_{r-1},\beta_r,t).
\]

Every such path forces a pole of \(q_r(t,\beta,u)\) at the abscissa of its total sum. The pole accounting is unchanged because all fixed substitutions are independent of \(t\).

Suppose \(|A|\ge r+1\). Fix a pool of \(r+1\) allowed points for the first slot. For each element \(U\in(r-1)A\), choose one ordered representation in the remaining slots. Each running sum forbids at most one value of the first point. At least one choice in the pool gives a path with all running sums nonzero. Its total point is \(P_1+U\) and has at most \(r+1\) preimages, because specifying the first point determines \(U\). Passing to abscissae loses at most another factor of two. Therefore

\[
Y_{\mathrm{fin}}\ge \frac{|(r-1)A|}{2(r+1)}\ge \frac{|rA|}{4N(r+1)}.
\]

The last step uses \(|rA|\le |A|\,|(r-1)A|\). If \(N,r=|G|^{o(1)}\) and \(|rA|>\sqrt{|G|}\), the inversion charge on the sparse chain is \(|G|^{1/2-o(1)}\). This bound does not require the auxiliary-depth condition from the [chain support invariant](semaev-chain-bounded-auxiliary-replay.md).

## From degree charges to operation counts

If each inverted scalar has at most \(|G|^{o(1)}\) finite zeros and the scalar advice has negligible total charge, the preceding lower bounds also bound the number of inversions up to a subpower factor. This is a restriction on the scalar interface. Unrestricted arithmetic circuits can create a high-degree numerator in few operations. For instance \(t^{(p-1)/2}-1\) has \((p-1)/2\) roots in \(\mathbb F_p\) and can be evaluated by repeated squaring. Small monomial count or few scalar instructions therefore does not bound the inversion charge. The parametric refutation model also differs from search that returns only a verified point tuple. A concrete proof on one finite target need not extend to a parametric proof.

There is a direct bound if each scalar supplied to the derivation is computed by a formula in \(t\) and target-independent constants. By induction on a formula, the maximum of the numerator and denominator degrees of its value is at most the number of target leaves. At a binary gate, clearing denominators adds the bounds of the two operands, and inversion exchanges the numerator and denominator. Count the leaves in each distinct formula supplied to the derivation, allowing its value to be reused in arbitrary row operations. These formulas must account for every scalar coefficient beyond those inherited from linear row addition, ordinary polynomial multiplication and the source equations. The union of the poles of their outputs contains all poles in the multiplier proof. Thus the direct refutation uses at least \(Y\) target leaves, and the ternary chain uses at least \(Y_{\mathrm{fin}}\). If the target-dependent input leaves are source coefficients of degree at most \(e\) in place of \(t\), divide these lower bounds by \(e\). The formula assumption concerns the scalar interface and permits reuse of solving rows. A scalar circuit with shared subformulas is outside this conclusion.
