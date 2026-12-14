# Shared quotient circuits for Semaev inverses

Let \(B\subseteq\mathbb F_p\) have size \(N\), let \(J=(g(X_1),\ldots,g(X_r))\) be its monic grid ideal, and write

\[
 R=\mathbb F_p[X_1,\ldots,X_r]/J\cong \prod_{\beta\in B^r}\mathbb F_p.
\]

A quotient circuit represents an element of \(R[t]\) by additions and multiplications. Its intermediate polynomials need not be expanded, and reducing them to a normal grid polynomial is not part of the gate count. Let \(S(t)\in R[t]\) be the class of \(S_{r+1}(X,t)\), with coefficients \(c_0,\ldots,c_d\) for \(d=2^{r-1}\). Each component \(S_\beta(t)\) is nonzero. The signed-sum criterion shows that every finite root lies in \(\mathbb F_{p^2}\), since all lifts of the finite field labels are defined there. If all labels have rational lifts, every finite root lies in \(\mathbb F_p\).

## A compact parametric inverse

Let \(Z(t)\in\mathbb F_p[t]\) be nonzero and vanish at every finite root of every \(S_\beta\). Put \(M=Z^d\). Then \(S_\beta\) divides \(M\) on each cell, even when roots repeat. Given a division-free scalar circuit of size \(L\) producing \(M\), we can construct a shared quotient circuit for \(Q\in R[t]\) satisfying \(SQ=M\), using \(O(d^3(L+1)+d\log p)\) gates beyond the input coefficients \(c_i\). Hence \(Q/M\) represents \(1/S\) in the grid algebra over \(\mathbb F_p(t)\), with one scalar inversion.

First split the cells by the actual degree of \(S_\beta\). The orthogonal idempotents

\[
e_j=c_j^{p-1}\prod_{i>j}(1-c_i^{p-1})\quad (0\le j\le d)
\]

sum to one. The idempotent \(e_j\) is one exactly at the cells of degree \(j\). On those cells \(c_j^{p-2}\) is the inverse of the leading coefficient. Use the globally monic polynomial

\[
f_j(t)=t^j+\sum_{i<j}e_jc_j^{p-2}c_i t^i,
\]

which is \(S_\beta/(c_j)_\beta\) at the active cells for \(j\), and \(t^j\) elsewhere. For each \(j\ge1\) compute \(M=Q_jf_j+R_j\) while storing \(R_j\) as an array of \(j\) coefficients and \(Q_j\) as a circuit. Lift each gate of the scalar circuit for \(M\) to this quotient-and-remainder representation. Addition is componentwise. For multiplication, if a gate has inputs \(Q_1f_j+R_1\) and \(Q_2f_j+R_2\), divide the small product \(R_1R_2=q_0f_j+r_0\) by monic long division. The new quotient and remainder are

\[
Q_1Q_2f_j+Q_1R_2+Q_2R_1+q_0,\qquad r_0.
\]

The array computation costs \(O(j^2)\) gates over \(R\). The quotient expression reuses the incoming circuits and costs a constant number of additional multiplications and additions in \(R[t]\). Take \(Q_0=M\). At a cell of degree \(j\) the remainder \(R_j\) is zero, so the circuit

\[
Q=\sum_{j=0}^d e_jc_j^{p-2}Q_j
\]

obeys \(SQ=M\). Summing \(O(j^2)\) over \(j\) proves the stated gate bound. The powers used in the idempotents and the leading coefficient normalization are computed by repeated squaring.

For all grids, one may take \(Z=t^{p^2}-t\), which uses \(O(\log p)\) shared gates. This gives a small generic circuit even when the inversion pole bound is large, but it does not specialize to any target in \(\mathbb F_p\). For a rational grid in an odd-order subgroup, write the curve as \(y^2=f(x)\). One may instead take \(Z=f(t)^{(p-1)/2}-1\). Every represented finite target has \(f(t)\) a nonzero square. This choice specializes to a valid inverse at all targets with nonsquare \(f(t)\), and offers no new criterion on rational targets.

For any specified unsatisfiable \(a\in\mathbb F_p\), one may take \(Z=(t-a)^{p^2-1}-1\). Its roots include all elements of \(\mathbb F_{p^2}\) except \(a\), and \(Z(a)=-1\). The resulting candidate is a valid inverse at \(a\) exactly when \(S_\beta(a)\ne0\) for every cell. A simpler candidate for this concrete instance is \(S(a)^{p-2}\). Both observations concern generation of a quotient circuit. Verifying its claimed identity on the whole grid, or converting it into an ordinary polynomial-calculus proof with explicit grid reductions, is a separate operation.

## Constructing the direct source without expanding it

For a rational grid in an odd prime order subgroup, the coefficient inputs \(c_i\) also have small shared quotient circuits. Interpolate one univariate polynomial that assigns a chosen rational \(y\)-coordinate to each grid label. It has degree less than \(N\). Evaluate this polynomial in each original variable to obtain the chosen point lifts as functions in \(R\). Group operations on point functions in \(R\) take \(O(\log p)\) gates. Use an infinity flag and the usual finite addition and doubling formulas on their respective cases. The case masks use \(a^{p-1}\) as the nonzero indicator. On a case where inversion is permitted its value is \(a^{p-2}\). This works componentwise, and every resulting point stays in the subgroup, so there is no nonidentity point of order two.

Use the assigned multihomogeneous resultant recursion. For \(s\ge3\) original point inputs and an affine target, the recursion uses a degree-two ternary form in a binary intermediate variable \((U,V)\) and a lower source of assigned intermediate degree \(e=2^{s-2}\). Homogenization in each input axis commutes with the resultant because the two coefficient groups occur in degrees \(e\) and two, respectively. If the first two points have different finite abscissae, the ternary form has leading coefficient \((x_1-x_2)^2\) and two roots given by the abscissae of \(P_1+P_2\) and \(P_1-P_2\). For equal finite abscissae it is \(V(bU+cV)\), where \(b=-4f(x_1)\ne0\). Here one of the two sums is \(O\) and the other has abscissa given by the finite root. If one input is \(O\), the ternary form is the square of the linear projective equation for the other abscissa, including \(V^2\) if both are \(O\). In those cases the scalar in front of the two normalized linear factors is one.

Multiplicativity of the homogeneous resultant now gives the product of the two lower-source evaluations at the indicated projective roots, times the ternary scalar to the power \(e\). The factor \(V\) for an infinity root evaluates the lower form at \([1:0]\) up to \((-1)^e=1\). The recursion terminates at the explicit ternary form. With coefficient arrays in \(t\), the total multiplication cost across the binary recursion is \(O(d^2)\), since each level doubles the number of nodes and halves the degree at each node. There are \(O(d)\) point sums and scalar powers, each costing \(O(\log p+r)\) gates. Together with lift interpolation, the direct source coefficients and the generic quotient witness have \(|G|^{o(1)}\)-size shared circuits in the balanced regime \(N=r2^{r-1}\) and \(\log p\asymp\log |G|=\Theta(r^2)\). This bound is for circuit representations in the quotient and does not bound the number of monomials of the source or witness in normal form.

For \(Z=t^p-t\) on a rational grid, the same recursion gives a shorter inverse circuit. Factor the explicit ternary source at every leaf. The result is \(S(t)=L\prod_{i=1}^{d}\ell_i(t)\) in \(R[t]\), where \(L\) is the product of the nonvanishing resultant scalars with their exponents, \(z_i\) is the finite-point flag for the leaf sum, and \(\ell_i=z_i(t-u_i)+(1-z_i)\). The dummy abscissa \(u_i\) on the infinity cells can be arbitrary. The factor \(\ell_i\) is \(t-u_i\) at a finite cell and one at an infinity cell. Put

\[
h_i=z_i\big((t-u_i)^{p-1}-1\big)+(1-z_i)(t^p-t).
\]

Since \(u_i^p=u_i\) in \(R\), each product \(\ell_i h_i\) equals \(t^p-t\). Thus \(L^{p-2}\prod_i h_i\) gives \(Q\) for \(M=(t^p-t)^d\). This uses \(O(d(\log p+r))\) gates beyond the lift interpolation, without forming the coefficient arrays.

## Specialization on all unsatisfiable rational targets is equivalent to a decision circuit

On a rational grid, let \(A_\mathrm{tar}\subseteq\mathbb F_p\) be the queried rational abscissae. Assume that it contains all represented abscissae. A division-free scalar circuit \(Z(t)\) that vanishes exactly at the represented abscissae within \(A_\mathrm{tar}\) gives a parametric inverse template by the preceding construction. The only scalar inversion is \(M^{-1}=Z^{-d}\), and it is defined precisely on the unsatisfiable queried abscissae. If no queried abscissa is unsatisfiable, use \(Z=t^p-t\) as a nonzero polynomial for the empty domain case.

Conversely, suppose a fixed parametric refutation template uses scalar arithmetic and inversions, and its numerical scalar gates are defined on every unsatisfiable queried abscissa. Its output circuit must be a correct parametric identity derived from the given sources or verified in the grid quotient. It cannot be defined on any represented abscissa, because the exact refutation would then specialize at a genuine grid zero. The domain can be recognized by a division-free circuit. Replace each scalar inversion of \(a\) by \(a^{p-2}\), keep a guard \(a^{p-1}\) for that gate, and multiply the guards. The product is one if the original scalar evaluation was defined, and zero otherwise. To see the latter, consider the first undefined inversion on the original gate order. Its simulated input is still correct and zero, so its guard is zero, whatever happens later. The same procedure handles denominators of any scalar advice presented by counted circuits. It costs \(O(\log p)\) extra gates per inversion, plus the original scalar arithmetic.

Thus a single small parametric quotient refutation template applicable at all unsatisfiable queried targets gives a small exact relation-decision circuit. A small decision circuit gives the template with only polynomial overhead in \(d,\log p\). If the template applies on only some unsatisfiable targets, its guards give a one-sided test for that subset. This equivalence and the compact generic circuits explain where the [inversion pole lower bound](semaev-uncapped-poles.md) stops controlling unrestricted shared arithmetic. They leave the cost of relation decision in the concrete representation and the conversion to verified sparse polynomial-calculus operations as separate questions.

On a concrete target, verification of the canonical quotient multiplier \(S(a)^{p-2}\) is itself relation decision. Its claimed product identity fails exactly on the grid solutions. A general verifier restricted to black-box evaluation on grid points cannot efficiently test zero against the indicator of one unknown distinct-label permutation orbit. There are \(\binom Nr\) such disjoint orbits. On the all-zero query path, \(W\) evaluations touch at most \(W\) orbits, so a uniformly chosen hidden orbit is detected with probability at most \(W/\binom Nr\). This oracle comparison does not imply the same bound for a verifier that inspects the Semaev circuit or the target coordinates.
