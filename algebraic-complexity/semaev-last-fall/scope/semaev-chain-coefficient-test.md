# A joint coefficient test for auxiliary Semaev chains

Let \(E\) be a smooth short Weierstrass curve in characteristic different from \(2\) and \(3\), and let \(t\) be a finite target abscissa. Use the ternary chain

\[
F_2=S_3(x_1,x_2,u_2),\quad F_j=S_3(u_{j-1},x_j,u_j)\ (3\le j<r),\quad
F_r=S_3(u_{r-1},x_r,t),
\]

with \(r\ge3\). This is the auxiliary encoding used in [Semaev 2015](https://arxiv.org/abs/1504.01175). We work with the chain equations themselves. An affine chain can omit decompositions whose intermediate sums are at infinity.

## Joint rank theorem

Choose a nonempty set \(T\subseteq\{1,\ldots,r-1\}\) of \(k\) tested original variables. On those axes use arbitrary monic grid polynomials of degree \(N\). Test the top \(w\) coefficients jointly, with \(1\le w\le N-2\). Write \(A=w+1\) and \(H=N-w\). Keep every other variable as a polynomial parameter. Prescribe exterior output degrees \(B_v\), with \(B_{u_j}\ge4\) and \(B_{x_i}\ge2\) for untested original variables.

For a subset \(J\subseteq\{2,\ldots,r\}\) of the equations, let \(d_v(J)=\sum_{j\in J}\deg_v F_j\). The coefficient space for \(J\) uses the interval \([H-d_{x_i}(J),N-1]\) on each tested axis and the degree bound \(B_v-d_v(J)\) on each exterior axis. From the space for \(J\) to that for \(J\setminus\{j\}\), multiply by \(F_j\), reduce on the tested axes, and retain the indicated intervals. Take the usual signs of the Koszul complex.

**Theorem.** Put \(c_j=|T\cap\{1,\ldots,j\}|\). If

\[
A>\sum_{j=2}^{r-1} c_j B_{u_j}+k B_{x_r},
\]

the projected Koszul complex is exact in every positive homological degree. In particular, if a sum of the allowed multiples of the \(F_j\) has zero joint top window, its multiplier tuple is the projection of a sum of ordinary pairwise Koszul relations. For the first \(r-1\) original axes and the smallest allowed exterior degrees, the sufficient bound is \(A>2r^2-6\).

**Coefficient pairing.** On each tested axis pair a normal polynomial \(q\) with \(h\) by \([x_i^{N-1}]\operatorname{NF}(qh)\). As in Section 4 of the manuscript, the interval starting at \(H-d_{x_i}(J)\) pairs perfectly with polynomials of degree at most \(w+d_{x_i}(J)-1\). Powers below the interval cannot reach the next window after multiplication by the relevant equation, since their exponent remains below that window's starting exponent and hence below \(N\). The projected maps coincide under the tensor pairings with dual multiplication on the tested axes and ordinary multiplication on exterior axes.

Let \(X=(\mathbb P^1)^{2r-2}\), let \(Z\) be the common zero subscheme of the homogenized \(F_j\), and put \(L=\mathcal O_X((-A)_{i\in T},(B_v)_{v\notin T})\). Once regularity of the equations is established, the twisted Koszul resolution of \(\mathcal O_Z(L)\) has terms \(\bigoplus_{|J|=p} L(-d(J))\) in homological degree \(p\). Each summand has cohomology only in degree \(k\) by the projective-line formula and Künneth. On tested axes Serre duality gives the same dual multiplication maps as the pairings above. The hypercohomology spectral sequence is concentrated in one row. The homology in degree \(p\) of the projected complex is therefore \(H^{k-p}(Z,L|_Z)\). In particular, the kernel of the joint test modulo projected pairwise Koszul relations is \(H^{k-1}(Z,L|_Z)\). See [the Koszul regularity criterion](https://stacks.math.columbia.edu/tag/062D).

**Graph filtration.** Work over an algebraic closure, and pull back to \(E^{2r-2}\) by the product abscissa map. This is finite locally free of rank \(2^{2r-2}\), so normalized trace splits pullback on cohomology. Each pulled-back equation is a sum, with possible multiplicities, of the graph divisors given by the signed elliptic sum. Each graph solves for the next auxiliary point, or for the final point in the last equation. The support description follows on the finite locus from the signed-sum condition. On any active variable the restriction to infinity is a nonzero leading form, the homogenization of the square of the difference of the other two abscissae, with the target specialized in the final equation. On inactive variables the equation is independent of the variable. A prime divisor on the cover lying over an infinity hyperplane would map onto it by finiteness. Thus there are no additional prime divisors at infinity. [Kosters and Yeo, Proposition 2.1](https://arxiv.org/abs/1503.08001)

After cutting by the first \(j\) equations, filter the structure sheaf by line bundles on the intersections obtained by choosing one signed graph per equation. This follows inductively. On every preceding graded piece, the next total divisor is Cartier because the next output coordinate remains free and each graph solves for it with coefficient \(1\) or \(-1\). Multiplication is injective there, and hence on the filtered sheaf. Tensoring the filtration with the next divisor preserves exactness because the corresponding \(\operatorname{Tor}_1\) vanishes on each graded piece. On each preceding graph intersection, peel off the components of the new divisor, including multiplicities, using the sequence for a sum of two effective Cartier divisors. This refines the filtration, with the extra twists given by negatives of restrictions of sums of preceding graph divisors. The same induction proves that the equations are regular on the cover, and faithful flatness descends exactness of their Koszul resolution to \(X\).

**Vanishing.** Each final signed graph intersection is \(E^{r-1}\), parametrized by the first \(r-1\) original points. An auxiliary point at index \(j\) is a signed sum of the first \(j\) points. The last point is a translated signed sum of all \(r-1\). Project to the untested free original points. The fibre is \(E^k\). On the fibre the auxiliary coordinate maps become translates of signed sums with \(c_j\) terms, the last point has \(k\) terms, and the other original exterior variables are constant.

For \(L_0=\mathcal O_E(O)\) and the product polarization \(P=\sum_i\operatorname{pr}_i^*L_0\) on this fibre, a signed sum \(s\) of \(c\) coordinates satisfies \(cP-s^*L_0\) nef. The theorem of the cube writes the difference on the participating coordinates as a sum of pullbacks of \(L_0\) by pair differences with signs. The other coordinates contribute nef terms. The pullback of \(\mathcal O_{\mathbb P^1}(1)\) is \(\mathcal O_E(2O)\). The inverse of the restricted \(L\) therefore has numerical class

\[
2\left(A-\sum_{j=2}^{r-1} c_j B_{u_j}-kB_{x_r}\right)P
+\text{a nef class}.
\]

Each earlier graph divisor is nef because it is the pullback of a point divisor under a signed sum on the ambient product. The inverses of the extra filtration twists therefore add nef classes. Under the strict inequality in the theorem the inverse line bundle is ample on every fibre. Serre duality and Mumford vanishing give fibre cohomology concentrated in degree \(k\). Cohomology and base change and Leray, as in Section 4 of the manuscript, give vanishing below \(k\) on each twisted graph. The filtration and normalized trace give \(H^i(Z,L|_Z)=0\) for \(i<k\), proving the theorem. The rank conclusion descends to the original field. See [Genestier and Ngô, Theorem 2.2.2](https://www.math.uchicago.edu/~ngo/Shimura.pdf).

## Two equations and the exterior-degree obstruction

For \(r=3\) and \(T=\{1,2\}\), write \(B=B_{u_2}\) and \(C=B_{x_3}\). The theorem requires \(A>2(B+C)\). In homological degrees \(0,1,2\), the dimensions of the coefficient spaces are

\[
\begin{aligned}
n_0&=(A-1)^2(B+1)(C+1),\\
n_1&=(A+1)^2(B-1)(C+1)+(A-1)^2(B-1)(C-1),\\
n_2&=(A+1)^2(B-3)(C-1).
\end{aligned}
\]

Consequently the kernel modulo Koszul relations has dimension at least

\[
n_1-n_0-n_2=8A(B+C)-4(A+1)^2.
\]

This is positive for \(2\le A\le2(B+C)-3\). That failure holds for every grid and target, independent of geometry. [The Lean calculation](SemaevChainDimension.lean) checks the linear-algebra implication and dimension arithmetic, taking the three window dimensions as inputs.

The generic threshold can be pinpointed further. Take a lift \(Q\) of \(t\) with \([2C]Q\ne O\), and set \(D=B+C-1\). Then the joint kernel consists of Koszul relations exactly when \(A>2D\).

Indeed, put \(Y=V(S_3(x_1,x_2,u))\) and \(Y_t=V(S_3(u,z,t))\). Both are defined by the homogenized equations. The chain is \(Y\times_{\mathbb P^1_u}Y_t\). The binary quadratic for the output of \(S_3\) is nowhere identically zero over the two input abscissae. For two equal finite inputs \(v\), if the quadratic and linear coefficients both vanish, the constant term is \((3v^2+a_4)^2\ne0\) by smoothness. When one input is infinite the remaining form is the square of a diagonal equation. The binary quadratic discriminant is \(16Z_1f_h(X_1,Z_1)Z_2f_h(X_2,Z_2)\), where \(f(X)=X^3+a_4X+a_6\) and \(f_h\) is its degree-three homogenization. For example, this follows from the addition formula for \(x(P_1\pm P_2)\). With the second input \(t\) fixed, \(f(t)\ne0\) by the hypothesis on \(Q\), and the branch divisor has four simple points. Thus \(Y_t\) is a smooth double cover, and the finite birational map \(P\mapsto(x(P),x(Q-P))\) identifies it with \(E\).

On this \(E\), let \(M=(x\circ(Q-\mathrm{id}))^*\mathcal O(C)\). The rank-two vector bundle \(x_*M\) has degree \(2C-2\) by Riemann–Roch. It has no sections after twisting by \(\mathcal O(-C)\), since \(M\otimes x^*\mathcal O(-C)\) has the nonzero degree-zero class \([2C]Q\). By splitting on \(\mathbb P^1\), it is \(\mathcal O(C-1)^{\oplus2}\). Finite base change and the projection formula now give

\[
H^1(Z,\mathcal O_Z(-A,-A,B,C))
\cong H^1(Y,\mathcal O_Y(-A,-A,D))^{\oplus2}.
\]

For \(A>2D\) the latter vanishes by the graph argument on the hypersurface \(Y\): on each \(E^2\) graph the inverse class is \(2(A-2D)P+2D(\operatorname{pr}_1-\operatorname{pr}_2)^*L_0\), with any filtration corrections nef. For \(A<2D\), the dimension obstruction above applies. At \(A=2D\), the double cover \(Y\to(\mathbb P^1)^2\) has the reduced vertical and horizontal branch divisor given by the discriminant. It is regular in codimension one and a hypersurface, hence normal. The finite map from \(E^2\) given by \((P,R)\mapsto(x(P),x(R),x(P+R))\) has generic fibres equal to simultaneous sign orbits. It identifies \(Y\) with \(E^2/\{\pm1\}\).

At this equality, the theorem of the square identifies the pullback of \(\mathcal O_Y(-2D,-2D,D)\) with \(\Delta^*x^*\mathcal O(-D)\), where \(\Delta(P,R)=P-R\). The isomorphism is equivariant. The natural sign actions on both fibres at \((O,O)\) are trivial, and any two isomorphisms of the line bundles differ by a scalar. Under the equivariant coordinate change \((P,R)\mapsto(P-R,R)\), Künneth and \(H^0(E,x^*\mathcal O(-D))=0\) identify the invariant \(H^1\) with \(H^1(\mathbb P^1,\mathcal O(-D))\). Taking sign invariants is exact in odd characteristic, so \(h^1(Y,\mathcal O_Y(-2D,-2D,D))=D-1>0\). The chain therefore has \(2(D-1)\) additional kernel directions at equality.

As a finite check, take \(E:y^2=x^3+2\) over \(\mathbb F_{17}\), \(t=0\), \(B=4\), \(C=2\), and use \(\{0,\ldots,A\}\) as both tested grids, so \(N=A+1\). The lift \((0,6)\) has order three, hence \([2C]Q\ne O\). Direct modular elimination gives quotient kernel dimensions \(32,8,0\) at \(A=9,10,11\), respectively.

## From coefficient rank to a degree lower bound

The test controls multiplier tuples within its stated exterior bounds. A cap on the derived row does not itself put the multipliers in these ranges. To propagate a support invariant, one needs representatives modulo syzygies with auxiliary degrees that stay controlled through multiplication and all grid reductions. Monic division in the auxiliary coordinates is unavailable: the leading coefficient of \(S_3(v,x,u)\) as a quadratic in \(u\) is \((v-x)^2\) and can vanish on the diagonal. The two-equation dimension bound shows why simply increasing the allowed auxiliary degree while holding the tested window fixed cannot supply the missing induction.

## What survives a restriction of the direct encoding

The [LWE size argument](../../bounded-error-lwe/lean/ternary-lwe-proof-size.md) uses a restriction that preserves a hard distribution and whose input rows can all be paid within the smaller degree cap. For the direct Semaev encoding, one can preserve the original target under a restriction by freezing an even number \(k\) of inputs to the same grid value \(a\). There is an exact factor, however, that clarifies the cost of the restricted input.

Write the arity-\(j\) recursion as a resultant in the intermediate variable \(U\), with ternary factor \(S_3(X,Y,U)\) of assigned degree two. Set \(X=Y=a\), so its top coefficient \((X-Y)^2\) vanishes. The homogenized ternary factor in \(U,V\) becomes \(V(bU+cV)\). Multiplicativity of the homogeneous resultant gives a factor \(\operatorname{Res}(V,S_{j-1}^{\mathrm h})\), which is, up to sign, the leading \(U\)-coefficient of \(S_{j-1}\). The leading-face identity identifies this with \(S_{j-2}^2\). This argument applies to the fixed-degree resultant before specialization and includes degree drops in both factors. In particular for \(r'=r-k\ge2\),

\[
 S_{r'+1}(X_{\mathrm{live}},t)^{\,2^{k/2}}
 \ \mid\ S_{r+1}(a,\ldots,a,X_{\mathrm{live}},t).
\]

Thus choosing a uniform \(N'=r'2^{r'-1}\)-element subgrid of the original shared grid and then choosing \(a\) in the subgrid preserves the uniform law for the smaller grid and the original independent target \(t\). No independence of the other signed target shifts is needed for the displayed factor.

For \(k\ge2\) the coefficient of \(\prod_{\mathrm{live}\ i}X_i^{2^{r-1}}\) in the restricted input is \(S_{k+1}(a,\ldots,a,t)^{2^{r'}}\), by the iterated leading-face identity. It is nonzero outside at most \(k+1\) finite target abscissae, since every signed sum of the fixed lifts has the form \((k-2j)P\) for a lift \(P\) of \(a\). Therefore the restricted input usually has literal total degree

\[
r'2^{r-1}=2^kN'.
\]

The existing smaller lower-bound event excludes derivations at a cap below \(D_0'=\Theta(r'N')\). Paying the restricted input as one literal multiple of the smaller source needs \(2^kN'\le D_0'-1\), hence \(k=O(\log r')\). This does not exclude other ways to pay its normal form. It does limit this direct transfer. Even if monomial supports are measured in coordinates centered at \(a\), deleting a uniform \(k\)-set leaves a support of size \(s\) intact with probability \(\binom{r-s}{k}/\binom r k\). For supports at the degree threshold \(s\asymp r'/4\) and \(k=O(\log r')\), this probability is only polynomially small in \(r\). The resulting union-bound size estimate cannot by itself separate proof size from the cost of writing the dense input.

The sparse ternary chain avoids this literal degree growth of the source equations. The remaining two requirements for a size transfer are a bounded-degree derivation invariant for its auxiliary multipliers and a restriction law for the chain that preserves a hard instance. The joint coefficient theorem above provides the test within prescribed rectangular bounds.

The direct degree theorem already gives a weaker length bound in polynomial calculus with coordinate multiplication. The low-degree obstruction of the theorem requires a proof to reach degree \(D_0\), while seed degrees are at most \(N\). Linear combinations cannot raise the maximum degree reached and each coordinate multiplication raises it by at most one. Reaching \(D_0\) therefore takes at least \(D_0-N=\Omega(rN)\) coordinate multiplication lines. This estimate counts new lines beyond the seeds and is only on the scale of the grid input size.
