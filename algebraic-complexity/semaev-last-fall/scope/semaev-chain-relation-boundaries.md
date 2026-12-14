# Boundary elimination and coefficient tests for rational Semaev chains

We use the ternary chain from the [joint coefficient test](semaev-chain-coefficient-test.md). For the probabilistic statements, take the [rational shared-grid law](semaev-rational-hit-moments.md) on an elliptic curve over \(\mathbb F_p\) of odd prime group order \(q_E\). The grid \(B\) of size \(N=r2^{r-1}\) is sampled from the nonidentity rational abscissae, and the target \(T\) is independently uniform among nonidentity rational points. Put \(M_j=2^j\binom Nj\). Write \(H\) for the event that at least one rational relation exists, including relations with repeated labels. At bounded density \(M_r/(q_E-1)=O(1)\), the moment argument gives \(\Pr(H)\gtrsim M_r/q_E\).

## Large exact boundary messages on successful instances

After randomly ordering the grid and independently orienting its lifts, write its points \(P_1,\ldots,P_N\). Any marginal of \(a\) of these points is a uniform list of independent points from the cyclic group of order \(q_E\), conditioned to be nonzero and distinct up to sign. This conditioning has probability \(1-O(a^2/q_E)\). In particular a nontrivial linear equation with coefficients in \(\{0,\pm1,\pm2\}\) in at most \(2r\) such points has probability \(O(1/q_E)\), since before conditioning one nonzero coefficient can be inverted. The constants are uniform in the equation and in the support.

At length \(j\), there are \(M_j\) signed vectors \(\sigma\) with distinct labels, and we write \(s_\sigma=\sum_i\sigma_i P_i\). If \(\tau\ne\pm\sigma\), either collision \(s_\sigma=\pm s_\tau\) is a nontrivial linear equation of the above type. Order the labels in each support by their grid indices. Exclude vectors having a zero prefix in this order, including a zero full sum. The expected number of excluded vectors or vectors in a collision between different sign classes is

\[
 O\left(\frac{jM_j+M_j^2}{q_E}\right).
\]

This calculation precedes conditioning on a hit. For any nonnegative random variable \(X\), \(\mathbb E[X\mid H]\le \mathbb E[X]/\Pr(H)\). Thus the conditional expected excluded fraction is \(O((j+M_j)/M_r)\). For \(\lfloor r/3\rfloor\le j\le \lceil2r/3\rceil\), we have \(M_j/M_r=2^{-\Omega(r^2)}\), by the binomial formula for \(M_j\) and the given \(N\). Markov's inequality and a union bound give an excluded fraction \(o(1)\) simultaneously at these lengths with conditional probability \(1-2^{-\Omega(r^2)}\).

**Prefix.** Each remaining vector realizes a finite path of the first \(j\) summands. Its boundary is \(x(s_\sigma)\), which identifies exactly the two global orientations among the remaining vectors. The feasible prefix boundaries therefore contain at least \((1-o(1))M_j/2\) distinct field values. Every nonzero univariate polynomial vanishing on them has at least this degree. In particular this applies at the midpoint \(j=\lfloor r/2\rfloor\).

**Suffix.** Orient the target as \(T\) and build the suffix backwards. Its left boundary is \(x(T-s_\sigma)\). Failure of a backwards partial path to stay finite requires \(T\) to equal one of the partial sums, an event of probability \(O(1/q_E)\) before conditioning. Equality of two finite boundary abscissae requires either \(s_\sigma=s_\tau\) or \(2T=s_\sigma+s_\tau\). The first equality for \(\sigma\ne\tau\) has probability \(O(1/q_E)\), including for opposite orientations. The second has the same bound since \(T\) is independent and multiplication by two is invertible. The preceding excluded-fraction estimate holds for suffix vectors as well. A nonzero univariate suffix message must have degree at least \((1-o(1))M_j\).

**Interior block.** For a length-\(j\) block with two boundary variables, choose any signed vector with full sum \(R=s_\sigma\ne O\), and start at a point \(P\). Excluding the finitely many points for which an intermediate sum is infinite, the block realizes

\[
C_R = \overline{\{(x(P),x(P+R)):P\in E\}}\subseteq (\mathbb P^1)^2.
\]

The closure is irreducible with bidegree \((2,2)\). Indeed, each projection composed with the map from \(E\) has degree two, and the map from \(E\) is generically one-to-one. The only possible second preimage of a pair from \(P\) is \(-P\), and \(x(P+R)=x(-P+R)\) implies either \([2]P=O\) or \([2]R=O\). The second case is excluded since the rational group has odd prime order. Comparing generic fibres of the first projection for \(C_R\) and \(C_{R'}\) likewise gives \(C_R=C_{R'}\) exactly when \(R'\in\{R,-R\}\): the equations \(P+R=\pm(\pm P+R')\) either hold for only finitely many \(P\) or give \(R'=\pm R\). The defining affine polynomial of \(C_R\) is a scalar multiple of \(S_3(u,x(R),v)\), which vanishes on the curve and has its full bidegree.

Any nonzero polynomial in the two boundary coordinates that vanishes on every feasible geometric block path must be divisible by the distinct factors for these curves. Its individual degrees are at least \((1-o(1))M_j\) on the same event. If the boundary paths are required to be rational, each chosen vector still supplies at least \(q_E-(j+1)\) rational parameters \(P\) with finite paths. A polynomial of bidegree \((a,b)\) restricts to a rational function on \(E\) with pole degree at most \(2(a+b)\). If \(2(a+b)<q_E-(j+1)\), vanishing on all these rational paths forces it to vanish on the curve, so the same divisibility applies. Otherwise the total degree is already at least \((q_E-j-1)/2\), which exceeds \(M_j\) in the length range above at bounded density.

These are degree lower bounds for methods that explicitly construct exact nonzero polynomial messages in the boundary variables of eliminated blocks. For forward elimination the midpoint alone gives degree \(\Omega(M_{\lfloor r/2\rfloor})\). For any binary contraction tree on consecutive blocks of summands, a deepest node with more than \(2r/3\) leaves has a child with more than \(r/3\) and at most \(2r/3\) leaves. The corresponding prefix, suffix, or interior block forces degree \(\Omega(M_{\lfloor r/3\rfloor})\) if the tree materializes such a message there. At balanced density \(M_r/(q_E-1)=\Theta(1)\), these scales are \(q_E^{1/2+o(1)}\) and \(q_E^{1/3+o(1)}\), respectively. The bounds apply to literal output degree or to the cost of listing all boundary values in a one-boundary message. A compressed representation, a multivariate proof, or a method that finds only a single relation has no obligation to produce these messages.

## Generic elimination and the cost of base-only denominators

Write \(X=(x_1,\ldots,x_r)\), and let \(\mathcal A\) be the forward chain algebra over the rational function field in \(X\), with equations \(F_2,\ldots,F_{r-1}\). Successive quadratic choices correspond to the abscissae of the signed partial sums. Over an algebraic closure of the function field these choices are distinct. One way to see the required generic distinctness is to work on the product of the original elliptic curves. Two signed sums that are different modulo global sign have distinct abscissae away from a proper union of signed-sum divisors. Each signed sum map is nonconstant. Thus \(\mathcal A\) is finite separable of rank \(2^{r-2}\), and the possible \(u_{r-1}\) are the roots of \(S_r(x_1,\ldots,x_{r-1},U)\). Put \(a=[U^{2^{r-2}}]S_r=S_{r-1}(x_1,\ldots,x_{r-1})^2\), using the leading-face identity. The resultant formula gives

\[
 S_{r+1}(X,t)=a^2\operatorname{Norm}_{\mathcal A}(F_r)
\]

up to the scalar convention for the summation polynomials. Multiplication by the adjugate of the matrix of \(F_r\) consequently gives an algebraic transfer identity for witnesses over the rational function field. For example, with the displayed normalization, a chain equality \(h=F_r z\) in \(\mathcal A\) gives \(a^2\operatorname{adj}(M_{F_r})h=S_{r+1}z\) as a vector identity. A base polynomial representative of these vector operations requires control of denominators and of degree under grid reduction.

There is an unavoidable pole cost if auxiliary powers are lowered in the generic forward algebra using a denominator in the original coordinates alone. For \(2\le j\le r-1\), consider the all-positive graph of the forward chain on \(E^r\), with \(u_i=x(P_1+\cdots+P_i)\), and the prime divisor \(D_j\) cut out by \(P_1+\cdots+P_j=O\). At its generic point each \(x_i\) and every \(u_i\) for \(i\ne j\) is regular. The function \(u_j\) has pole order two there, because addition realizes the sum as a smooth projection after a change of coordinates, and \(x\) has a double pole at \(O\). The product abscissa map is étale at this generic point. The image divisor has equation \(S_j(x_1,\ldots,x_j)=0\). For \(j=2\) this is the diagonal. For \(j\ge3\), the signed-sum criterion identifies the finite zero set of \(S_j\) with the image, since changing the signs of the original points preserves their abscissae. The zero set is irreducible as an open part of the image of \(D_j\). The multiplicity of \(S_j\) on it is one, since the \(2^{j-2}\) roots in a generic last-coordinate fibre are distinct signed partial-sum abscissae. The individual degree in each of the \(j\) inputs is \(2^{j-2}\), also valid for \(S_2\).

Suppose a polynomial identity on the generic forward chain with \(a_0\ne0\) has the form

\[
 a_0(X)u_j^e=\sum_{h=0}^b b_h(X,u_{\ne j})u_j^h,\qquad e>b,
\]

with polynomial coefficients \(b_h\). The right side has valuation at least \(-2b\) on \(D_j\). The left side has valuation \(\operatorname{ord}_{S_j}(a_0)-2e\), by étaleness. Consequently

\[
 S_j^{2(e-b)}\mid a_0,
 \qquad \deg_{x_i}a_0\ge 2(e-b)2^{j-2}\quad(1\le i\le j).
\]

This applies even when other auxiliary variables occur on the right. It explains an exponential distortion in generic transfers that first clear base-only denominators and then reduce on the original grids. The bound is on the degree before grid reduction. Controlling representatives after passage to the split finite grid algebra is a separate question.

## A rectangular joint coefficient test using all untested differences

Use the coefficient windows of the [joint coefficient test](semaev-chain-coefficient-test.md) on any nonempty proper subset \(I\subset\{1,\ldots,r\}\) of original axes. Write \(k=|I|\), \(m=r-k\), and as there let \(A=w+1\) for window width \(w\), with output exterior bounds \(B_{x_i}\ge2\) and \(B_{u_j}\ge4\). Put \(c_j=|I\cap\{1,\ldots,j\}|\) and \(e_j=j-c_j\). The projected Koszul complex is exact in positive degrees if

\[
 A m^2 > k\sum_{i\notin I} B_{x_i}
  + \sum_{j=2}^{r-1} B_{u_j}
       \big[c_j(m-e_j)^2+(k-c_j)e_j^2\big].
\]

To prove this, keep the same projective-line cohomology and signed graph filtration as in that test. On a final graph component, absorb the signs into the original lifted points so that \(\sum_{i=1}^{r}P_i=Q\) for a fixed lift \(Q\) of \(t\), and \(u_j=x(\sum_{i\le j}P_i)\). This reorientation is possible because successive equations transmit any later sign on a prefix uniformly to all points in that prefix, and abscissa is even. Project this graph component onto \(E^{m-1}\) using the differences of the untested points from a distinguished untested point. The projection is a translate of a split homomorphism, with a section obtained by taking the distinguished point zero and using one tested point to complete the total sum. Its fibres are translates of the abelian variety of dimension \(k\) given by equal untested points and total sum zero. Cover that variety by \(E^k\) using \(P_i=[m]V_i\) for \(i\in I\) and \(P_i=-\sum_{a\in I}V_a\) for \(i\notin I\). This map is finite and surjective because its kernel is finite and the dimensions agree.

Write \(L_0=\mathcal O_E(O)\) and \(P_0=\sum_{a\in I}\operatorname{pr}_a^*L_0\) for the product polarization on the cover. The map for the \(j\)-th auxiliary coordinate on this cover, before applying abscissa, has coefficient vector \(\alpha_j\), whose entries on tested indices in the prefix are \(m-e_j\) and whose other entries are \(-e_j\). For an integer vector \(\alpha\) the theorem of the cube gives numerically

\[
 \|\alpha\|^2P_0-\left(\sum_{a\in I}\alpha_a\operatorname{pr}_a\right)^*L_0
 =\sum_{a<b}(\alpha_b\operatorname{pr}_a-\alpha_a\operatorname{pr}_b)^*L_0,
\]

which is nef. Untested originals have coefficient vector \((-1,\ldots,-1)\). Translations do not change these numerical classes. Since \(x^*\mathcal O(1)=\mathcal O_E(2O)\), the inverse bundle on each fibre pulls back to twice the coefficient in the displayed strict inequality times \(P_0\), plus a nef class. The graph-filtration corrections to the inverse remain nef, as they are restrictions of signed-sum graph divisors. The inverse is therefore ample on each fibre. Serre duality and Mumford vanishing concentrate the fibre cohomology in degree \(k\). Base change, Leray, the graph filtration, and the split abscissa pullback give vanishing below degree \(k\) on the chain scheme. As in the original test, the projective-line terms of the twisted Koszul resolution have cohomology only in degree \(k\). The grid pairings identify that row of the spectral sequence with the projected coefficient complex, proving its positive-degree exactness.

For example, for \(k=\lfloor r/2\rfloor\) one may take \(w=\lfloor N/2\rfloor\), every untested original bound equal to \(\lfloor N/3\rfloor\), and every auxiliary bound equal to \(\lfloor N/(20r^2)\rfloor\) for large \(r\). Dividing the inequality by \(m^2\), the total original cost is at most \(N/3\), and each auxiliary coefficient is at most \(k\), so the total auxiliary cost is at most \(N/40\). Thus the test allows a substantial exterior bound on every original coordinate. It controls the projected multiplier kernel modulo Koszul relations within the prescribed rectangles. A proof by capped multiplication still requires representatives modulo syzygies that can be kept inside those auxiliary rectangles at every step.
