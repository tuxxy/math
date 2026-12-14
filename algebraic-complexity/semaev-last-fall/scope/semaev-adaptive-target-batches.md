# Affine target reuse in coordinate-aware relation search

Let \(E/\mathbb F_p\) be a smooth elliptic curve with odd prime rational group order \(q\), and fix \(G\ne O\) and a factor-base abscissa set \(B\subseteq x(E(\mathbb F_p)\setminus\{O\})\) of size \(N\). Sample \(H=[h]G\) uniformly from \(E(\mathbb F_p)\). The factor base and all preprocessed data are independent of \(H\). The procedure may use the challenge in affine point operations, form its own targets with known sampling scalars, and keep coordinate-dependent numerical outputs for later computations. The bounds below require a local pole-degree condition when those outputs enter a new coordinate test.

## The model using two affine targets

There may also be independent uniform points \(U_1,\ldots,U_k\in E(\mathbb F_p)\) supplied as input registers, without revealing sampling scalars. Put \(X=(H,U_1,\ldots,U_k)\). An affine register is \(R+\sum_i[c_i]X_i\), with a known constant point \(R\in E(\mathbb F_p)\) and coefficients \(c_i\in\mathbb Z/q\mathbb Z\). The constants and coefficients are fixed along each path of discrete decisions. Group additions, negations, and multiplication by path-fixed scalars may be performed directly. Equality and lookup by affine point registers may be used, including comparisons between registers from different targets. Each stored or accessed point register costs at least one unit of work, including each lookup key prepared before the challenge. This permits \(Q=[a]G+[b]H\) for any chosen, known \(a,b\), including \(b\) sampled independently of the challenge. One can condition on the procedure's independent coins at the outset. A point sampled by a revealed scalar from those coins is then a path-fixed constant or offset, not a random coordinate of \(X\).

Each coordinate instruction specifies its own pair \((P_1,P_2)\) of affine registers. The matrix entries it uses, including augmented columns and any reused values, are expressed as rational functions over \(\mathbb F_p\) on the surface \(A=E\times E\) in the two coordinates \((P_1,P_2)\). A test that uses just one register is included. Let

\[
L=E\times\{O\}+\{O\}\times E,
\qquad d(D)=D\cdot L.
\]

The instruction specifies a common effective divisor \(\Delta\) with \(d(\Delta)\le\delta\), where \(\delta\ge1\) is fixed. Each matrix entry has poles bounded by \(\Delta\). The program's evaluation of the instruction uses a designated undefined outcome on \(\operatorname{supp}\Delta\). Outside it the program evaluates the stated rational representation. Numerators or denominators taken from minors may have their own zeros after this evaluation. Every instruction's presentation is fixed along the discrete path and must hold on the actual inputs at that instruction. In particular, a matrix which combines numerical results from earlier coordinate tests needs such a joint presentation.

The coordinate instructions and their charges are as follows.

- An exact rank query, an individual pivot predicate, or an equality test of a bounded number of coefficients expressed as ratios of minors has size \(s\ge1\). Every matrix used in the instruction has dimensions at most \(s\). A pivot predicate is a scalar test of the stated pivot candidate. Inspecting a list of pivot predicates requires paying for their tests. The instruction costs at least \(s\) units.
- A query may read all the roots in \(B\) of an extracted univariate row. Its coefficients have a common denominator given by a minor, with numerators bounded by the polar divisors of minors of size at most \(s\). The matrix size charge of at least \(s\) applies to each such query. The same charge applies to extracting a scalar for use as a coordinate of a proposed relation. Extraction may keep the numerical value in memory. A later test of it is a separate instruction and pays for its own presentation. If an extracted number is undefined, that event is a discrete outcome.
- A proposal uses a path-fixed affine target \(Q=R+\sum_i[c_i]X_i\) and \(r\) abscissae, each either a fixed label or an extracted scalar. A proposal with a nonzero coefficient vector is called nonconstant. A proposal and its verification each cost at least one unit. Verification gives only the exact existence of signs on rational lifts in \(B\) summing to \(Q\), or checks a specified sign vector fixed along the discrete path. Success for a useful relation is exact acceptance of a nonconstant proposal. In the case \(X=(H)\), this is exactly the requirement that the right-hand side have a nonzero challenge coefficient. An additional success event may be a correct proposed value of \(h\) whose numerical value is fixed by the discrete path, with at least one unit charged per guess.

The total work \(W\) includes the sum of the sizes charged to coordinate instructions. In particular, a later equality query on an earlier high-rank output must pay its own presentation size even if the numerical value has been stored. Control and integer coefficients may depend on the discrete outcomes and on independent coins. Numerical data in memory enter control through the listed coordinate and affine-register instructions. The procedure can interleave and reopen targets and can choose when to abandon each one. The bound also applies to a procedure that first constructs many constant-target relations, then uses them in later tests satisfying these conditions.

**Theorem.** In this model, the probability of a useful relation or a correct guess of \(h\) within work \(W\) is at most

\[
O\!\left(\frac{W^2+(2^r+1)W}{q}+\frac{N\delta W}{\sqrt q}\right).
\tag{1}
\]

In particular, when \(N\delta=q^{o(1)}\) and \(2^r=q^{o(1)}\), constant success probability requires \(q^{1/2-o(1)}\) work. This includes \(N=r2^{r-1}\), \(\log q=(1+o(1))r\log N\), and a polynomial bound on \(\delta\) in \(N\) and \(r\).

### Incidence with a cyclic subgroup of the product

Let \(\Gamma\subseteq A(\mathbb F_p)\) be any subgroup of order \(q\), and \(T\in A(\mathbb F_p)\). There is at most one translate \(K\) of a geometric elliptic subgroup with \(d(K)<\sqrt q\) that contains all of \(T+\Gamma\). If it exists, put \(Z=K\). Otherwise put \(Z=A\). The test parameter \(Z\) is defined over \(\mathbb F_p\), contains all sampled points, and satisfies the following counting bound for every effective divisor \(D\) whose support does not contain \(Z\):

\[
\#((T+\Gamma)\cap\operatorname{supp}D)\le 2d(D)\sqrt q.
\tag{2}
\]

Here and in the proof, intersection classes are taken over the algebraic closure. The product polarization \(L\) is ample with \(L^2=2\). Translation preserves numerical divisor classes. Every effective divisor \(D\) satisfies \(D^2\ge0\), since a generic translate shares no component with \(D\). The Hodge index theorem gives \(D^2\le d(D)^2/2\). It also gives

\[
D\cdot C\le d(D)d(C)\qquad\text{for effective }D,C.
\tag{3}
\]

Indeed, subtract \(d(D)L/2\) and \(d(C)L/2\) from the respective classes. The negatives of their self-intersections are at most \(d(D)^2/2\) and \(d(C)^2/2\). Cauchy–Schwarz on the negative definite orthogonal complement of \(L\) gives (3). Distinct candidates \(K_1,K_2\) must intersect in at least \(q\) distinct points, while (3) makes \(K_1\cdot K_2<q\). This proves uniqueness. Galois conjugates of a candidate are again candidates, so the unique curve descends to \(\mathbb F_p\). When \(Z=K\), (3) bounds the number in (2) by the degree of the proper intersection \(D\cdot K\).

Suppose \(Z=A\). If \(d(D)\ge\sqrt q\), the bound holds by the size of \(T+\Gamma\). In the remaining case consider one geometric irreducible component \(C\) of \(D\), so \(d(C)<\sqrt q\). If \(C\) is a translate of an elliptic subgroup, its intersection with \(T+\Gamma\) is empty or a coset of a subgroup of \(\Gamma\). Primality of \(q\) and the absence of a candidate \(K\) give at most one point. If \(C\) is a different kind of curve, its normalization \(\widetilde C\) has genus at least two. A genus-zero curve has no nonconstant morphism to an abelian variety. A morphism from a genus-one curve into an abelian variety is a homomorphism after translation, so its one-dimensional image is an elliptic translate. If any nonidentity element of \(\Gamma\) stabilizes \(C\), the entire \(\Gamma\) acts by translation on \(C\) and lifts to a free action on \(\widetilde C\). The quotient of the smooth curve is finite étale of degree \(q\), also in characteristic \(q\), since the translating group here is constant and acts freely. Riemann–Hurwitz implies \(g(\widetilde C)-1\ge q\). Adjunction with \(K_A=0\), and the genus inequality for normalization, give

\[
g(\widetilde C)-1\le p_a(C)-1=C^2/2\le d(C)^2/4<q.
\]

Thus \(C\) and \(C+\gamma\) are distinct for all \(0\ne\gamma\in\Gamma\). If \(k_C=\#(C\cap(T+\Gamma))\), partition the ordered pairs of distinct intersection points by their difference. For each fixed nonzero difference, the number of such pairs is bounded by the proper intersection number \(C\cdot(C+\gamma)=C^2\). Consequently

\[
k_C(k_C-1)\le(q-1)C^2\le(q-1)d(C)^2/2.
\]

It follows that \(k_C\le1+d(C)\sqrt{q/2}\). The degrees of the geometric components, counted with their multiplicities, sum to \(d(D)\), and each is a positive integer. Summing yields (2). The source facts used here are the [Hodge index theorem](https://grothendiecksga.com/read/sga6/en/XIII-7.html), [adjunction](https://math.umd.edu/~pbrosnan/notes/Surfaces/sect0016.html), [rigidity for abelian varieties](https://www.jmilne.org/math/CourseNotes/AV110.pdf), [the free finite group quotient](https://stacks.math.columbia.edu/tag/07S5), and [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B).

### Default answers for coordinate tests

Fix a local pair of affine registers. Its coefficient matrix over \(\mathbb Z/q\mathbb Z\) has rank zero, one, or two. In rank zero the pair is a known constant. In rank one it is uniform on \(T+\Gamma\) for some order-\(q\) subgroup as above. In rank two it is uniform on all of \(E(\mathbb F_p)^2\). In this last case take \(Z=A\). For any effective \(D\), the probability to lie in its support is at most \(d(D)/q\) by the independent-divisor bound below. In each nonconstant case, a generic answer in \(\mathbb F_p(Z)\) therefore differs from the specialized answer only on a set that can be bounded by a divisor of known degree, or by its proper restriction to \(Z\).

For rank one and \(Z=K\), if the pole exclusion divisor \(\Delta\) contains \(K\), the outcome is undefined everywhere on the sampled set and is the default. Otherwise its restriction to \(K\) has degree at most \(\delta d(K)\) by (3), and the matrix entries restrict as rational functions on \(K\) with poles bounded by that restriction. Use that matrix over \(\mathbb F_p(K)\). This also accounts for a minor that vanishes identically after the restriction. In the other nonconstant cases use the matrix over \(\mathbb F_p(A)\). Along a fixed path of discrete tests the following bounds apply, with the poles and excluded points included.

- A minor of size \(j\le s\) has poles bounded by \(j\Delta\), or \(j\Delta|_K\) after restriction. A nonzero rational function has linearly equivalent zero and pole divisors. A rank decision uses a single nonzero maximal minor as a certificate of the generic rank. Larger minors vanish identically on \(Z\), and a matrix of generic rank zero has no possible higher rank at a point of defined evaluation. Thus one certificate and the input exclusion divisor suffice.
- Ratios of minors can be tested after clearing a bounded number of denominators. A nonzero numerator or denominator then has poles, and hence zeros, of degree \(O(\delta s)\) on \(A\), or \(O(\delta s d(K))\) on \(K\). An identically zero expression is zero everywhere it is defined. A denominator identically zero on \(Z\) gives the declared undefined result wherever the expressions entering it are defined. These rules cover pivot predicates and scalar equality tests even when the generic rank falls on \(K\).
- A row with a common denominator evaluated at one fixed \(b\in B\) has the same degree bound. To recover the set of its roots in \(B\), take the union over all \(b\) for which the intermediate zero or definedness answer can change. A scalar extracted for use in a proposal also has bounded poles. If its generic value is constant, it equals that constant wherever the expression is defined. If it is nonconstant, each of its \(N\) possible equalities to a grid label has a nonzero difference with the same bound.

It follows from (2) and the proper restriction bound that a rank, pivot, equality, or extraction-definedness outcome deviates from its generic value with probability \(O(\delta s/\sqrt q)\). A grid-root query, or the possibility of specializing a nonconstant extracted coordinate to some element of \(B\), costs \(O(N\delta s/\sqrt q)\). Rank two permits the stronger denominator \(q\) in both estimates. Each bound is unconditional over the initial challenge and random points for the fixed local presentation. Selection of one generic field for the whole algorithm is unnecessary.

### The transcript argument

Fix all independent coins. Follow the default answers along one deterministic path, stopping before its declared charges would exceed \(W\). For each used extracted coordinate, also mark the active inputs for which a generically nonconstant coordinate belongs to \(B\). Count these at its charged extraction operation, so the same coordinate can be reused without paying a second probability charge. Affine registers with different coefficient vectors coincide with probability \(1/q\), by conditioning on the other coordinates and solving for one independent input with nonzero coefficient. When the vectors agree, equality is determined by the constant points. Affine register equality and lookup thus use the formal affine comparison as their default. The at most \(W^2\) possible register pairs along the default path account for all departures caused by affine comparisons.

For a proposal on the default path with a generically nonconstant coordinate, set the default verification answer to failure. Any valid specialization requires one of the marked coordinate events. All other proposals use tuples constant along the default path, outside the marked events. A fixed tuple represents at most \(2^r\) targets, so when the proposed affine target has a nonzero coefficient vector, acceptance has probability at most \(2^r/q\). Take failure as its default answer as well. If the target and tuple are both constant, the defined verification's outcome is constant. A path-fixed guess of \(h\) is correct with probability \(1/q\).

Any first departure from these default answers occurs at an instruction on the default path. No assumption of conditional uniformity after earlier adaptive observations is needed. The union over that path costs \(O(N\delta W/\sqrt q)\) for coordinate tests and marked coordinates, because their declared sizes sum to at most \(W\). Group register collisions cost \(O(W^2/q)\). Constant-tuple verification and fixed guesses cost \(O((2^r+1)W/q)\). These cover both departure and success along the default path and give (1).

For example, fresh direct Semaev Macaulay rows depending on either of two affine targets have \(\delta\le4d\) with \(d=2^{r-1}\). The pole bound is \(2d\) on each infinity axis. A matrix with blocks built from two targets can use both sets of rows, and its minors can mix them. This bound applies even when the two target scalars are unrelated modulo \(q\). Raw sparse ternary rows with the same two target parameters have bounded pole degree. A bank of accumulated coordinate functions still needs a proof of its common pole bound. In particular, the theorem charges a later scalar comparison of a stored numerical value at its local presentation size. Arbitrary coordinate arithmetic, bit-level routing, and unrestricted evaluation and comparison of saved scalars can exceed these hypotheses. The degree bound in the Semaev manuscript and the work bound here concern different operations.

The proof also covers a mixture of these probes and the [one-parameter probes](index-calculus-affine-transcript.md). The corresponding charges are \(\sum_j L_j\delta_j s_j/q\) for instructions with a one-point or full-rank parameter, and \(\sum_j L_j\delta_j s_j/\sqrt q\) for genuinely dependent two-point instructions, where \(L_j\) counts grid candidates or is one for an individual rank or scalar test. These charges can be combined on the same default path. For example, large-list grid-root extraction can use one parameter with an explicit charged factor base of any size, while rank and individual coefficient tests can mix two arbitrary affine targets. If the total presentation sizes are at most \(W\) and \(\delta_j=q^{o(1)}\) uniformly, these two contributions are \(O(q^{o(1)}W^2/q)\) and \(O(q^{o(1)}W/\sqrt q)\). The square-root exponent survives without requiring a subpower factor-base size in this mixed case.

## Independently sampled batches in higher dimension

Let \(C_1,\ldots,C_b\) be smooth projective geometrically integral curves, and take independent rational points \(z_i\in C_i(\mathbb F_p)\) with maximum point masses \(\rho_i\). For an effective divisor \(D\) on their product, let \(e_i\) be the degree of its line bundle along a fibre of the \(i\)-th axis. These degrees are nonnegative and independent of the other coordinates, by constancy of the fibre Hilbert polynomial for the product projection and a line bundle. Then

\[
\Pr[(z_1,\ldots,z_b)\in\operatorname{supp}D]\le\sum_i\rho_i e_i.
\tag{4}
\]

For the induction, fix the first \(b-1\) coordinates. A last-axis fibre not contained in \(D\) contributes conditional probability at most \(\rho_b e_b\). All bases of contained fibres are in the support of the restriction to any sampled last-coordinate slice not contained in \(D\). This proper restriction is an effective divisor on the remaining product with degrees \(e_1,\ldots,e_{b-1}\), so induction bounds the probability of the contained fibres. If every sampled last-coordinate slice lies in \(D\), each is a distinct divisor component and \(e_b\) is at least the number of supported values of \(z_b\). Then \(\rho_b e_b\ge1\) suffices. The one-variable base case is the usual count of zeros of a section. In particular, (4) includes diagonal divisor components such as the pole of \(x(z_1+z_2-R)\) on \(E^2\).

For uniform independent elliptic points, the same proof of a default transcript can use (4) for any number of local parameter points as long as those points are independent. In particular, one may take independent affine forms of the uniform \(X_i\) and choose a different system of forms at each instruction. Full coefficient rank over \(\mathbb Z/q\mathbb Z\) makes the forms uniform independent. Replace the common pole bound on \(A\) by \(\sum_i e_i(\Delta)\le\delta\). In this full-rank batch setting the test and extraction bounds have denominator \(q\), and

\[
\Pr[\text{success}]=O\!\left(\frac{W^2+(2^r+1)W+N\delta W}{q}\right)
\]

with the sum-of-sizes charge. If separate matrix charges only bound each inspected size by \(W\), dimension counting still yields \(O(((N\delta+1)W^2+(2^r+1)W)/q)\). The curve incidence argument supplies an exception estimate for pairs of dependent forms. Dependence among more than two forms, arbitrary nonlinear target formation, and a standard operation-count analysis of general numerical reuse remain outside these bounds.
