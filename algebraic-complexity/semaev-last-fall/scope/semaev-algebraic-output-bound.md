# An agreement bound for algebraic ECDLP outputs

Let \(G\) generate a subgroup of prime order \(q\) of \(E(\mathbb F_p)\), with \(q<2p\). For \(Q=[u]G\), \(0\le u<q\), put \(L(Q)=u\bmod p\). This is the scalar in the [fixed grid coefficient reduction](semaev-top-coefficient-ecdlp.md). Every field value has at most two preimages. We extend the shift and intersection method of [Coppersmith and Shparlinski, Theorem 3](https://link.springer.com/article/10.1007/s001450010002) to the graph of this function on an elliptic curve.

## The bidegree inequality

Let \(P(Q,z)\ne0\) have degree at most \(b\) in \(z\), with coefficients in \(L(\Delta)\) for a common effective pole divisor \(\Delta\) of degree \(a\) on \(E\). Let \(n\) count inputs where the coefficients are defined and \(P(Q,L(Q))=0\). If \(q\ne p\), the geometric argument gives

\[
 n\le 3(a+b)+2\sqrt{(q-1)ab}.
 \tag{1}
\]

For \(b\ge p\) this is immediate from \(n\le q<2p\). Otherwise clear the prescribed poles by viewing the homogenization of \(P\) as a section on \(E\times\mathbb P^1\). Its zero divisor has class \(\pi_E^*\Delta+b\pi_2^*\mathcal O(1)\). Use its geometric irreducible components. Assign each graph point counted in \(n\) to one component that contains it. For component \(C_i\), write \(n_i\) for the number assigned and \((a_i,b_i)\) for its numerical class. The Picard group of the trivial projective-line bundle gives this two-degree description, with \(C_i^2=2a_i b_i\). Both degrees are nonnegative, the number of components is at most \(a+b\), and \(\sum_i a_i\le a\), \(\sum_i b_i\le b\). A vertical fibre contains at most one graph point and a horizontal fibre at most two.

For other components, fix a nonzero shift \(h\) modulo \(q\), using \(1\le h<q\). In every pair of graph points with input difference \([h]G\), the output difference is one of \(c=h,h-q\) in \(\mathbb F_p\). For \(c\ne0\), the translate by \(([h]G,c)\) cannot preserve \(C_i\). Otherwise, after \(q\) iterations the component is preserved by \((0,qc)\). A general fibre of its projection to \(E\) would then contain an orbit of \(p\) distinct finite points, impossible since its degree is \(b_i<p\). Thus the number of pairs for each nonzero \(c\) is at most the proper intersection number \(2a_i b_i\). Translating \(E\) and shifting the affine coordinate on \(\mathbb P^1\) preserve the numerical class.

There are at most two shifts with a zero candidate constant, since \(q<2p\). For these shifts use the trivial bound \(n_i\) on all pairs with that input difference. Over all shifts this gives

\[
 n_i(n_i-1)\le 2n_i+4(q-1)a_i b_i,
 \qquad n_i\le 3+2\sqrt{(q-1)a_i b_i}.
\]

The final inequality also holds for the horizontal and vertical components. Sum and use Cauchy–Schwarz on \(\sum_i\sqrt{a_i b_i}\), which yields (1). The argument allows arbitrary root choice at each input. Coefficients and roots need not be explicitly expanded in the solver's representation.

The [Lean check](ECDLPAlgebraicIncidence.lean) proves the finite difference count with exceptional shifts and the component sum inequality. The geometric intersection argument supplying the per-shift count is in the written proof above.

## The resultant argument

The bound can be strengthened, including when \(q=p\), to

\[
 n\le a+2b+2\sqrt{(q-1)ab}.
 \tag{2}
\]

If \(P\) is monic, omit the additive \(a\) in (2). For the proof first take \(P\) monic. At each place the minimum valuation among the coefficients of a monic polynomial is nonpositive. This valuation is additive under multiplication: scale each polynomial by a power of a local uniformizer so its coefficients are integral and one is a unit, then reduce their product in the residue polynomial ring. Hence the least effective divisor bounding the coefficient poles of \(P\) is the sum of those of its monic irreducible factors over \(\mathbb F_p(E)\), counting multiplicity. For factor \(F_i\), denote this divisor by \(\Delta_i\), its degree by \(a_i\), and the factor degree by \(b_i\).

Assign each successful input to one factor vanishing on its graph point. Factors with \(a_i=0\) have constant coefficients and account for at most \(2b_i\) inputs each. If \(0<a_i<q\), compare \(F_i(Q,z)\) with \(F_i(Q+[h]G,z+c)\) for any nonzero shift \(h\) and either carry \(c=h,h-q\) in \(\mathbb F_p\). Both are monic irreducible. If they shared a factor they would be equal. Shifting \(z\) by a constant preserves the least coefficient pole divisor, since the change of coefficients is invertible over every local ring on \(E\). Equality would therefore make \(\Delta_i\) invariant under a nonidentity order-\(q\) translation. Its nonempty support would contain an orbit of length \(q\), contrary to \(a_i<q\). This applies even when \(c=0\).

The resultant is thus a nonzero rational function of \(Q\), with pole degree at most \(2a_i b_i\) by its Sylvester determinant. Wherever both inputs are assigned to \(F_i\) and have output difference \(c\), the specialized polynomials have a common root, so this resultant is zero there. They are defined at these inputs because the factor pole divisors sum to the pole divisor of \(P\). Counting pairs gives \(n_i(n_i-1)\le4(q-1)a_i b_i\), hence \(n_i\le1+2\sqrt{(q-1)a_i b_i}\). This last inequality also holds for \(a_i\ge q\) by \(n_i\le q\). Sum the constant and nonconstant contributions using Cauchy–Schwarz.

For general \(P\), divide by its nonzero leading coefficient \(c_b\) using the actual degree if it is less than \(b\). At most \(a\) inputs are lost to zeros of \(c_b\). The normalized polynomial has a common pole divisor \(\Delta+\operatorname{div}(c_b)\), which is effective and still has degree \(a\). The monic estimate gives (2).

## Root and eigenvalue extraction

For a fixed matrix pencil \(A(Q)+zB(Q)\) of size \(s\), assume every entry of \(A,B\) has poles bounded by a common divisor of degree \(\delta\), and its determinant is not identically zero. Substituting that determinant into (2) gives a success fraction at most

\[
 \frac{s(\delta+2)}{q}+2s\sqrt{\delta/q}.
\]

Every output meeting the pencil's determinant test satisfies the inequality, even if the solver chooses a root by an arbitrary calculation on the actual coordinates. The same applies to a nonzero minor of a rectangular pencil when success requires its vanishing. In a block elimination, the determinant of an invertible block times the determinant of the Schur complement equals the original determinant. When the block is defined and invertible, a zero read from the Schur complement can therefore be charged to the original pencil. This can avoid charging inflated degrees of intermediate fractions. For a compiled menu of such pencils with arbitrary routing and total size \(W\), the correctness sets add, giving success \(O(W\sqrt{\delta/q})\) for a uniform bound \(1\le\delta\le q\). Subpower \(\delta\) yields the square-root exponent for this extraction interface.

Over a curve of genus one, if \(a>0\), the space \(L(a[O])\) has dimension \(a\). For any \(n\) prescribed graph points away from \(O\), the space of polynomials of \(z\)-degree at most \(b\) with those coefficients has dimension \(a(b+1)\). When \(a(b+1)>n\), it contains a nonzero relation vanishing at all the prescribed points, by imposing \(n\) linear conditions. Thus a degree-only incidence bound of this type cannot exceed the square-root scale for balanced bidegrees. Constructing, evaluating, or solving a pencil with high-degree entries can use sharing that is not charged by its bidegree. An arbitrary ECDLP program need not produce a pencil at all.
