# Extracting witnesses from a compact Semaev indicator

Let \(G\le E(\mathbb F_p)\) have odd prime order \(q\), with \(p>3\), and take \(N=r2^{r-1}\) with \(r\to\infty\). For the sampling statements, \(B\) is a uniform \(N\)-element subset of the nonidentity abscissae of \(G\), and \(Q\) is independent and uniform in \(G\setminus\{O\}\). Write \(A\) for the \(2N\) lifts of \(B\), \(t=x(Q)\), and \(M=2^r\binom Nr\). Assume \(M/(q-1)\to\lambda\in(0,\infty)\). In particular \(N^2/q=o(1)\), \(r^2/N=o(1)\) and \(r,N,2^r=q^{o(1)}\). For circuit size estimates in terms of \(q\), assume also \(\log p=O(\log q)\).

Let \(R=\mathbb F_p[X_1,\ldots,X_r]/(g_B(X_1),\ldots,g_B(X_r))\) be the split grid algebra, and write \(S_t=S_{r+1}(X,t)\). The element \(I_t=1-S_t^{p-1}\) is the indicator of grid solutions on each concrete finite target. It has a [small quotient circuit](semaev-quotient-circuits.md) even at balanced density. We consider the cost of obtaining a witness from it.

## The number of relations at balanced density

Let \(Z\) count distinct-label signed supports summing to \(Q\), with order of the \(r\) factors ignored. Then \(Z\) converges in law to \(\operatorname{Poisson}(\lambda)\). For each fixed \(j\), the fraction of targets with \(Z=j\) on a typical sampled grid converges in probability to \(e^{-\lambda}\lambda^j/j!\).

Order and orient the grid points randomly. Their joint law is that of independent uniform points of \(G\), conditioned to be nonzero and distinct up to sign. Include the condition that each target is nonzero. Its joint probability for any fixed number of targets is \(1-O(N^2/q)\).

For \(b\) independent targets and any fixed mixed factorial moment of total order \(k\), write its equations as rows \((\sigma,-e_j)\) over \(\mathbb F_q\). Here \(\sigma\) has exactly \(r\) nonzero coordinates in \(\{1,-1\}\), and \(j\in\{1,\ldots,b\}\) selects the target. Factorial moments prohibit a repeated row within each target class, and different classes have different rows. Before conditioning, a system of rank \(a\) has probability \(q^{-a}\).

If a basis of \(a\) rows has disjoint original supports, any combination with two or more nonzero coefficients has at least \(2r\) nonzero original coordinates. A combination with one nonzero coefficient can give a valid row only by taking that basis row itself, because the negative unit target coordinate fixes its coefficient. Thus every rank-deficient system of distinct rows has overlapping original supports in any basis. For any choice of the basis positions, the number of such basis tuples is \(O_k((r^2/N)M^a)\), by the overlap probability for two uniform \(r\)-element supports. A projection onto \(a\) pivot coordinates is injective on the row span, so each remaining row has at most \(3^a\) choices. The contribution of deficient systems is therefore

\[
O_k\!\left(\frac{r^2}{N}\sum_{a=1}^{k-1} (M/q)^a\right)=o(1).
\]

Among the systems of full rank, \((1-O_k(r^2/N))M^k\) have disjoint supports. For such a system, none of the equations excluded by the conditioning lies in the span. Each excluded equation uses at most two original coordinates, while any nonzero combination of disjoint rows uses at least \(r\ge3\). Conditional on this system of equations, each excluded event therefore has probability \(1/q\). The union costs \(O(N^2/q)\), so the probability for a disjoint system after conditioning is \((1+O(N^2/q))q^{-k}\). The remaining full-rank systems contribute \(O_k((r^2/N)(M/q)^k)\). These estimates give the mixed factorial moments of independent Poisson variables of mean \(\lambda\). The Poisson law is moment-determinate, so the joint law converges. Taking two independent targets on the same grid gives convergence in second moment of the empirical fraction of targets with \(Z=j\).

The [repeated-label estimate](semaev-rational-hit-moments.md) is \(O(r^2/N)\) at this density. The probability of two sign assignments on one distinct support both reaching \(Q\) is \(O(\binom Nr 2^{2r}/q^2)=o(1)\), by the rank-two count. These exceptions also have vanishing empirical fraction on a typical grid, by Markov's inequality. Consequently the empirical fractions of targets with no grid zero and with a single distinct-label permutation orbit of zeros tend to \(e^{-\lambda}\) and \(\lambda e^{-\lambda}\), respectively.

## The manuscript's full-field sampling law

Take a uniform \(N\)-element subset of \(\mathbb F_p\) and a uniform independent abscissa in \(\mathbb F_p\), with \(N^r/(r!p)\to\lambda_0\in(0,\infty)\). Let \(G_+\) and \(G_-\) be the Frobenius invariant and anti-invariant groups in \(E(\mathbb F_{p^2})\). Each is the rational group of an elliptic curve over \(\mathbb F_p\) and has size \(p+O(\sqrt p)\). Neither has nonidentity two-torsion because \(G_+\) has odd order and the two groups coincide on two-torsion. Every abscissa is of exactly one lift type. Conditional on the grid's label counts for the two types, the two within-type grids are uniform. With failure probability \(O(N^{-1/2})\), both counts \(J_+,J_-\) equal \(N/2+O(N^{3/4}+N/\sqrt p)\), by hypergeometric variance and the size estimates. On this event \(2^r\binom{J_\pm}{r}/(|G_\pm|-1)=(1+o(1))N^r/(r!p)\). The conditional target given its type can be oriented uniformly as a group point of that type.

The factorial-moment proof works in either group, even when its order is composite. Take the rank of the rows over \(\mathbb Q\). For a rank-\(a\) system of a fixed number of rows with entries in \(\{0,1,-1\}\), select a nonsingular integer \(a\)-minor. Its determinant \(h\) is nonzero and bounded in terms of the moment order. After fixing the other variables, the adjugate bounds each pivot point to a fibre of multiplication by \(h\), of cardinality at most \(h^2\) on an elliptic curve. The probability of the system is thus \(O_k(|G_\pm|^{-a})\). Rank-deficient systems give the same negligible contribution as before, using the pivot-coordinate count over \(\mathbb Q\). Disjoint-support systems have exact probability \(|G_\pm|^{-k}\), by solving one coefficient-one equation per support. Each excluded conditioning equation is independent of those rows over \(\mathbb Q\), so its probability conditional on the system is \(O_k(1/|G_\pm|)\). The same proof gives the mixed moments for each type on the same grid, uniformly through the typical range of counts \(J_\pm\).

A mixed-type distinct-label tuple realizing a nonzero target must have its opposite-type part sum to zero. As in the [full-field grid count](semaev-rational-hit-moments.md#variant-using-the-manuscripts-full-field-grid), specifying all but one opposite-type lift and the type pattern bounds its expected number by \(O(\lambda_0 2^r/p)\). The repeated-label estimate there is \(O(\lambda_0r^2/N)\). Both arguments are symmetric in the two types and only use the elliptic multiplication-fibre bound. Consequently the fractions of all field abscissae with no grid zero and with a single permutation orbit converge in probability to \(e^{-\lambda_0}\) and \(\lambda_0 e^{-\lambda_0}\) on a typical full-field grid.

This also sharpens the sampling guarantee for the manuscript's degree lower bound at balanced density. Off the exponentially small exceptional events above, all occupied labels belong to at most \(Z\) distinct signed supports of size \(r\). For any fixed \(k\), the within-type factorial moment \(\mathbb E[(Z)_k]\) is bounded on the typical range of \(J_\pm\). Hence \(\Pr(Z>r^3)=O_k(r^{-3k})\) there. The readout determinant has failure \(2^{-\Omega(r^2)}\) under the original joint law. The proof of the main theorem only needs the determinant and at most \(r^4\) occupied labels, so the joint failure is \(O_A(r^{-A})\) for every fixed \(A>0\). Conditioning on satisfiability or unsatisfiability separately preserves the estimate since both have limiting probabilities in \((0,1)\). This remains a degree statement for the direct encoding.

## Exact trace extraction

For a fixed grid, write \(\operatorname{Tr}(f)=\sum_{\beta\in B^r} f(\beta)\), the trace of multiplication by \(f\) in the split algebra. On a target with a single distinct-label orbit and labels \(b_1,\ldots,b_r\), the observables

\[
\frac{\operatorname{Tr}(I_t X_1^j)}{(r-1)!}
=\sum_{i=1}^r b_i^j,\qquad 1\le j\le r
\]

give its power sums. Newton's identities recover \(\prod_i(U-b_i)\) since \(p>r\) for sufficiently large \(r\). Evaluating this polynomial on \(B\) gives the labels, and testing their \(2^r\) orientations gives a verified relation. These steps take \(q^{o(1)}\) work after the \(r\) traces.

Every trace above vanishes at targets with no grid zero, and at least one is nonzero on any single distinct-label orbit. Otherwise Newton's identities would give \(U^r\) as its polynomial. On a typical grid, at least one exact trace observable therefore requires pole degree \(\Omega(q)\) in any meromorphic presentation on \(E\) defined and correct at all nonidentity targets. A nonzero rational function must have at least as much pole degree as the number of these distinct zeros.

For a fixed \(b\in B\), the marginal \(m_b(Q)=\operatorname{Tr}(I_t\mathbf 1_{X_1=b})\) has an even stronger zero count whenever it is nonzero somewhere. Its support is contained in the set of targets representable using \(b\), of size at most

\[
2^r\binom{N+r-2}{r-1}=O(qr/N).
\]

To count the targets, choose the remaining multiset of \(r-1\) labels and the signs of all \(r\) factors. Hence an exact meromorphic presentation of \(m_b\) on \(E\) requires pole degree at least \(q-1-O(qr/N)\). One can obtain the same \(\Omega(q)\) bounds using the abscissa line, where each finite target abscissa counts at most two points. These estimates concern exact projection and rational degree. Shared arithmetic can produce functions of large degree in few gates.

## The coefficient functional in the extraction problem

Let \(\tau(f)\) be the coefficient of \(\prod_i X_i^{N-1}\) in the canonical grid normal form of \(f\). By the same tensor Lagrange pairing used in the coefficient test,

\[
 \tau(f)=\sum_{\beta\in B^r}\frac{f(\beta)}{\prod_i g'_B(\beta_i)}.
\]

Multiplying by \(\prod_i g'_B(X_i)\) before the read gives the exact trace. For off-grid \(a=(a_i)_i\) the canonical evaluation of \(f\) at \(a\) is

\[
 \tau\!\left(f\prod_i\frac{g_B(a_i)}{a_i-X_i}\right),
\]

where the denominators are units of the split quotient. This gives a coefficient-readout form of the [off-grid extraction oracle](semaev-selector-rank.md#off-grid-evaluation-of-the-canonical-form). The [Lean identity](SemaevOffGridReadout.lean) identifies this weighted readout with evaluation of the canonical shared-grid normal form.

For every diagonal anchor \(a=(z,\ldots,z)\) outside the grid, this oracle applied to \(I_t\) is nonzero on a single distinct-label permutation orbit. Every term in the Lagrange evaluation has the same nonzero product of the \(r\) univariate Lagrange factors, and \(r!\ne0\) in the field. The oracle vanishes on all no-hit targets. On typical balanced grids it therefore requires pole degree \(\Omega(q)\) for a rational presentation on the whole rational target set, or \(\Omega(p)\) on the manuscript's full abscissa line. This identifies a high-degree observable for witness extraction using the original functional. The masked derivation invariant concerns legal polynomial rows, and evaluating this scalar from an implicit quotient circuit need not provide such a row.

## Exact algebra and spectral sketches

The following bounds hold for each fixed grid. Let \(K\) be the function field of the target line or curve, or a finite extension, and let an exact algebra sketch be a unital map \(K\otimes R\to\operatorname{Mat}_s(K)\). The \(N^r\) primitive grid idempotents have orthogonal images. At most \(s\) images can be nonzero, by their independent nonzero image subspaces. Each grid idempotent is a polynomial in the \(X_i\) with constant coefficients, given by a product of the univariate Lagrange idempotents. Every identically zero image therefore remains zero at any target where the generator matrices specialize. This conclusion also holds at any place chosen above a target when the matrices are algebraic functions.

It follows that the sketch can have nonzero image of \(I_t\) only when \(Q\) is represented by one of at most \(s\) fixed grid cells. This gives at most \(2^r s\) group targets. There is no bound required on the degree of the matrix entries. Arithmetic in the sketch can reuse its matrices and use the indicator's full Fermat exponent.

A weaker symbolic requirement also suffices. Put \(S_\beta(t)=S_t(\beta)\) and let \(L\) be the set of distinct polynomials \(S_\beta(t)\). A spectral sketch is an \(s\times s\) matrix \(D(t)\) over \(K\) satisfying \(\prod_{f\in L}(D(t)-f(t)I)=0\) as a symbolic identity. Its characteristic polynomial has factors \(Y-f(t)\) for at most \(s\) fixed \(f\). The determinant identity remains valid wherever \(D(t)\) specializes, so a zero eigenvalue requires a zero of one of those \(f(t)\). There are at most \(2^r s\) finite group targets, by the signed-sum criterion, or at most \(2s\max_{f\in L}\deg f\) by the root count. Specialized eigenvalues may merge. If \(p^h\ge s\), the filter \(I-D(t)^{p^h(p-1)}\) projects onto the generalized zero eigenspace. The \(p^h\)-th power kills the nilpotent part on each generalized eigenspace, and every specialized eigenvalue lies in \(\mathbb F_p\).

Charge each sketch by at least its dimension. With a fresh uniform target, the same count is conditional on the state that specifies the sketch. For calls on nonconstant affine targets, fix the outer default transcript as in the [affine-controller analysis](index-calculus-affine-transcript.md). The grid and parametric presentation must be fixed along that path. If sketch calls return a witness on a detected support and use one common miss token otherwise, including undefined specialization, their success contribution is \(O(2^r W/q)\) for total charged dimension \(W\), in addition to the outer transcript's own exceptions. Computation within the sketch may use arbitrary scalar arithmetic. The bound requires a symbolic identity and a charged dimension, and covers exact homomorphic or spectral compression. An arbitrary linear projection or numerical Krylov approximation need not preserve these identities.

A two-sided sketch can give up commutativity between blocks. Partition the variables into two blocks and take exact representations of their separate split grid algebras of dimensions \(s_L,s_R\), over the same target field. Apply any target-dependent bilinear matrix operation to the two images on a simple tensor and extend linearly to the full indicator. Matrix multiplication of two representations in the same ambient space is one admissible operation, without requiring the two images to commute. This operation need not be a homomorphism on the full algebra. Nevertheless at most \(s_Ls_R\) full cells can contribute, since the nonzero block images select fixed sets of at most \(s_L,s_R\) cells. At any target where the sketches and the bilinear map are defined, nonzero image of the indicator is therefore possible at at most \(2^r s_Ls_R\) group targets. Charging dimension of both block sketches gives an \(O(2^r W^2/q)\) success contribution across calls with total declared work \(W\). This retains the square-root exponent and allows arbitrary scalar circuit degrees in both sketches and in the bilinear map.

## What numerical specialization can encode

For two grid cells \(b,c\) and a finite abscissa \(a\), the scalar assignment

\[
X_i\ \mapsto\ b_i+(c_i-b_i)\bigl(1-(t-a)^{p-1}\bigr)
\]

is a valid one-dimensional grid representation at every \(t\in\mathbb F_p\). It selects \(c\) at \(a\) and \(b\) at all other values. If \(b\ne c\), there is no corresponding algebra homomorphism over the function field. Exactness restricted to finite targets therefore permits support to change with the target.

Even a symbolic presentation by a cyclic torsion module can encode an entire selector. Set \(D_0=\mathbb F_p[t]\), and for each represented finite abscissa \(a\) choose a witness cell \(\beta_a\). The solution algebra \((D_0\otimes R)/(S_t)\) surjects onto

\[
D_0\Big/\left(\prod_a(t-a)\right)
\]

by sending \(X_i\) to its interpolation polynomial taking value \((\beta_a)_i\) at \(a\). The grid and source equations vanish pointwise in this quotient. The quotient has one \(D_0\)-module generator and yields a witness on every represented target. An operation-count lower bound for such parameter-dependent contractions must charge the construction or evaluation of their selectors. Generic matrix width and generator count alone do not measure that cost.

For a torsion contraction presented as the cokernel of an \(s\)-row polynomial matrix over \(D_0\), a fixed nonzero \(s\)-minor detects this cost in degree. The matrix has full row rank over \(\mathbb F_p(t)\) because the generic cokernel is zero. At each target where the contraction exposes a nonzero fibre the minor vanishes. If the columns have degree bounds \(a_j\), the number of such abscissae is at most the sum of the \(a_j\) in the chosen minor. In particular a matrix of entry degrees at most \(a\) needs \(sa\ge Y\) to expose a fibre at \(Y\) targets. At balanced density, covering a positive fraction of hits needs \(sa=\Omega(q)\) on a typical grid. This degree bound also allows a one-generator presentation with a large annihilator. A shared circuit for the presentation need not pay its polynomial degree.
