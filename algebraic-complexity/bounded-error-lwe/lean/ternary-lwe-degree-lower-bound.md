# Degree lower bounds for random ternary-error LWE

Let \(q\) be prime with \(q=n^{\kappa+o(1)}\) for \(\kappa>0\). Sample \(m=o(n^3)\) independent uniform rows \(a_i\in\mathbb F_q^n\), with \(m/n\to\infty\). For any secret \(s\) and errors \(e_i\in\{-1,0,1\}\), let \(b_i=a_i\cdot s+e_i\). Put \(\ell_i=a_i\cdot x\), and use the equations

\[
f_i=(\ell_i-b_i)^3-(\ell_i-b_i),\qquad x_j^q-x_j .
\]

Write \(V_D\) for the least linear space containing the inputs of degree at most \(D\) and closed under literal multiplication when the product has degree at most \(D\).

**Theorem.** With probability \(1-n^{-\omega(1)}\) over the rows, simultaneously for every secret and ternary error vector, \(V_5\) has no nonzero polynomial of degree at most two, while each \(x_j-s_j\) belongs to the ideal. In particular the last-fall degree is at least six. If \(m=o(n^2)\), the same statement holds for \(V_6\), giving last-fall degree at least seven. This stronger result includes the sample threshold in the cubic-decoder formulation.

## What rules out reuse

Let \(S_d\) denote homogeneous forms of degree \(d\) in the secret variables. The needed rank event is injectivity of

\[
S_2^{\,m}\longrightarrow S_5,\qquad
(Q_i)_i\longmapsto\sum_i Q_i\ell_i^3 .
\tag{1}
\]

This event implies injectivity for homogeneous multipliers of degrees zero and one as well: multiply a putative relation by a suitable power of a nonzero variable. Therefore, for any nonzero tuple of multipliers \(M_i\) of degree at most two,

\[
\deg\left(\sum_i M_i f_i\right)=3+\max_i\deg M_i.
\tag{2}
\]

Indeed, the highest-degree terms in the representation sum to the application of the corresponding injective map to the highest homogeneous parts of the multipliers attaining the maximum.

The field equations have degree \(q>5\) for large \(n\). Let \(W\) be the space of the direct representations in (2). For any nonzero row in \(W\), multiplying by a polynomial within cap five preserves the multiplier budget by (2) and additivity of total degree on nonzero products. Thus \(W\) is closed under the rules defining \(V_5\). Conversely each summand in \(W\) is legal at cap five, so \(V_5=W\). Equation (2) excludes every nonzero row of degree at most two. The accompanying [Lean proof](TernaryLWECappedDegree.lean) checks this closure step from strictness of the direct representations.

## A full-rank specialization

Work in \(v=6t\) variables over any field of characteristic greater than five, with six coordinate groups labelled by the elements of an auxiliary field of order \(t\), a power of two with \(t\ge8\). The auxiliary field is for labelling only. Choose six distinct evaluation points in it. The \(t^3\) rows are indexed by polynomials of degree at most two in the label field. Each linear form \(\ell_R\) has one supported coordinate per group, at the label given by evaluation of \(R\) at that group's point. Give each supported coordinate an independent indeterminate weight. Any three group labels determine a row. Work over the field of rational functions in the weights.

Consider a relation \(\sum_R \ell_R^3 Q_R=0\). A variable is off the support of a row if its label differs from the row's label in its group. We show that all \(Q_R\) are zero.

**Two distinct off-support variables.** First suppose the variables come from different groups \(A,B\). Fix the two unordered labels in each of \(A,B\), one supported and one off in a contributing row. For each of the four other groups \(C\), use the coefficients of degree-five monomials consisting of the four fixed coordinates and one \(C\) coordinate. The cube must supply one coordinate from each of \(A,B,C\), since it cannot supply both distinct coordinates in \(A\) or in \(B\). The remaining two variables are off the support of the contributing row. The unknown columns are the four choices of supported pair in \(A,B\), with \(t\) rows of the design per choice. Assign one distinct group \(C\) to each choice. Within that group the \(t\) rows of the choice match bijectively to the equations by the third label. This gives a perfect matching of columns to equations. After factoring out six times the two fixed support weights from each column, every nonzero matrix entry is the weight of the row in its equation's \(C\) group. These are distinct indeterminates at distinct entries. The matching supplies a monomial in the determinant that cannot cancel, so the matrix is invertible.

If the two distinct off-support variables are in the same group \(A\), fix the three labels in that group and one label in a second group \(B\). Use coefficients of monomials consisting of the three fixed \(A\) variables, the \(B\) variable and one \(C\) variable. There are three choices of the supported \(A\) label. Use three distinct groups \(C\) and the same matching argument. Thus every quadratic coefficient on two distinct off-support variables is zero.

**One off-support variable, or its square.** Fix a group \(A\) and two distinct labels \(a,a'\) there. We use monomials containing both coordinates. After the preceding step, only rows whose \(A\) label is \(a\) or \(a'\) can contribute. A row with any other label would require a multiplier containing the two distinct off-support variables. The desired columns have a single off-support variable in \(A\), multiplied by a supported variable or by itself. These coefficients do not mix with columns for other pairs of \(A\) labels in the selected monomials.

For this coefficient subsystem, partition the five other groups into \(U,V\), each with at least two groups. Specialize the weights of rows with \(A=a\) to one in \(A\) and \(U\), and to zero in \(V\). Do the reverse for rows with \(A=a'\), retaining weight one in \(A\). For a specific row of the first type and two distinct groups \(B,C\in U\), use its labels \(b,c\) in the outputs \(aa'b^2c,\ aa'bc^2,\ a^2a'bc,\ a(a')^2bc\), writing labels for the corresponding coordinate variables. A row of the opposite type cannot supply a cubic factor in any of these monomials because only its \(A\) coordinate could appear and the exponent of that coordinate is at most two. Among rows of the same type, only the specified row contributes. A different label at \(B\) or \(C\) would either leave a missing variable or require a second distinct off-support variable in the multiplier.

Writing \(p,b_0,c_0\) for the coefficients of \(aa',a'b,a'c\) in the specified multiplier, the first three equations, after division by three, are

\[
p+2b_0+c_0=0,\qquad
p+b_0+2c_0=0,\qquad
2p+b_0+c_0=0.
\]

They force \(p=b_0=c_0=0\) since the determinant is \(4\) up to sign. The fourth equation is six times the coefficient of \((a')^2\), so that coefficient is also zero. Varying \(B,C\) handles all supported partners in \(U\).

For a supported partner in \(B\in V\), use output \(aa'bcd\), with \(c,d\) the labels of the specified row in two distinct groups \(C,D\in U\). Rows of the opposite type again cannot provide a cubic factor: only \(A\) and \(B\) have weight one among the output coordinates, which are squarefree. For a row of the first type, the cube must supply \(acd\), selecting the row uniquely. The equation gives six times the coefficient of \(a'b\), killing that coefficient. The argument is symmetric for the opposite type. For every fixed pair of labels this proves full rank at a specialization, hence over the rational function field. The different specializations are used only to certify the nonvanishing of minors, and need not agree with each other.

**Only supported variables.** In each multiplier, the remaining monomials use only its row's support. Use any three support coordinates of that row and the six output monomials of degree five with all three exponents positive, supported on those coordinates alone. Only the specified row contributes. Rescale its three supported coordinates by their nonzero weights. Multiplication by \((X+Y+Z)^3\), retaining these six monomials, has matrix

\[
\begin{pmatrix}
6&3&0&3&1&0\\
3&6&3&3&3&0\\
0&3&6&1&3&0\\
3&3&0&6&3&3\\
0&3&3&3&6&3\\
0&1&0&3&3&6
\end{pmatrix}
\]

when indexing the inputs and outputs by lexicographically increasing exponent tuples. Its determinant is \(4320\) up to sign, a unit in the stated characteristic. Varying the triple forces every remaining coefficient in \(Q_R\) to be zero.

This proves (1) for the design of \(t^3\) rows and thus for any subfamily. In particular a full-column minor for \(m\le t^3\) is a nonzero polynomial in the \(mv\) row entries. Its degree is at most \(3m\binom{v+1}{2}\).

## Returning to the original finite-field law

Choose \(b=\lfloor n/(24\lceil m^{1/3}\rceil)\rfloor\), which tends to infinity. Let \(K=\mathbb F_{q^b}\), let \(\theta_1,\ldots,\theta_b\) be an \(\mathbb F_q\)-basis, and take \(t\) to be the largest power of two at most \(n/(6b)\). For large \(n\), \(t^3\ge m\) and \(n/2<6bt\le n\). Partition a subset of \(6bt\) original coordinates into \(6t\) groups of size \(b\). Substitute \(x_{j,k}=\theta_k z_j\) on this subset and zero outside it. One may also independently scale any selected original coordinate by a fixed nonzero scalar of \(\mathbb F_q\) before substituting.

For every fixed scaled substitution, the independent uniform original rows become independent uniform rows in \(K^{6t}\). By the nonzero-minor argument and the polynomial zero bound over \(K\), the restricted map fails injectivity with probability \(O(mn^2/q^b)\).

Choose a constant number of subsets of size \(6bt\) that between them contain every coordinate pair. For example, split the original coordinates into five nearly equal parts and extend each union of two parts to size \(6bt\). On each subset take all tests obtained by scaling either one coordinate or a pair of coordinates, using the three possible nonzero scalars \(1,2,3\) at the coordinates being scaled. The total number of fixed substitutions is \(O(n^2)\). A quadratic syzygy over the original field restricts to a syzygy for each such test. If the restricted maps are all injective, each restricted multiplier is zero for all the selected scalings. Univariate interpolation in a scale isolates a diagonal quadratic coefficient. Bivariate interpolation in two scales isolates the mixed coefficient, multiplied by the nonzero product of the two substituted coordinates. This works even if those coordinates map to the same \(z_j\). Hence every original quadratic coefficient is zero. The union bound for failure of (1) is \(O(n^7/q^b)=n^{-\omega(1)}\).

For uniqueness simultaneously over all secrets and errors, it suffices to exclude a nonzero \(u\in\mathbb F_q^n\) with \(Au\in\{-2,-1,0,1,2\}^m\). Its probability is at most \((q^n-1)(5/q)^m=n^{-\omega(1)}\). Modulo the field equations the coordinate ring is the product of \(\mathbb F_q\) over all field points. With a unique solution the sample equations then cut out precisely the planted point, so all \(x_j-s_j\) belong to the full ideal. This completes the proof.

## Degree six modulo the pairwise relations

Assume \(m=o(n^2)\). We show that

\[
\sum_i \ell_i^3 Q_i=0,\qquad Q_i\in S_3,
\quad\Longrightarrow\quad
Q_i=\sum_{j\ne i}c_{ij}\ell_j^3,\quad c_{ij}=-c_{ji}
\tag{3}
\]

with high probability. The two ingredients are cubic first-jet interpolation and concentration for pure powers.

**First-jet interpolation.** For each \(i\) with \(\ell_i\ne0\), write \(H_i=\ker\ell_i\) in the space of directions, and write \(a'_p\) for the coefficient point of \(\ell_p|_{H_i}\), for \(p\ne i\). The cubic symbol map \(P\mapsto (\nabla P(a'_p))_{p\ne i}\) is surjective with high probability. By the perfect differential pairing in degree three it is dual, up to the nonzero factor two, to the map sending a tuple of linear forms to \(\sum_{p\ne i}(\ell_p|_{H_i})^2 L_p\).

Here is a full-rank specialization for this latter map in \(3t\) variables and \(t^2\) rows. Use three groups of \(t\) coordinates and one supported coordinate per group at the labels \((a,b,c=a+b)\) in \(\mathbb Z/t\mathbb Z\), with independent weights. Any two labels determine the row. For an off-support multiplier in group \(A\), fix the two \(A\) labels \(a,a'\). The outputs \(aa'b\) or \(aa'c\) can only use that pair of off-support columns and a square term supported in \(A\) and \(B\), or \(A\) and \(C\), respectively. To certify rank for these columns, specialize the \(A\) weights to one and use only \(B\) for rows of type \(a\), only \(C\) for rows of type \(a'\). Each output then selects a unique column. Repeating for the other groups kills all off-support columns over the rational function field. For the remaining columns, the coefficients of \(a^2b,ab^2\) select a unique row, and after normalization give \(2u_A+u_B=u_A+2u_B=0\). The same with another pair of groups makes all supported coefficients vanish.

Conditioned on \(\ell_i\ne0\), the other restrictions are independent uniform forms in \(n-1\) variables. Use the same extension-field grouping as above, now of degree \(\lfloor(n-1)/(12\lceil\sqrt m\rceil)\rfloor\) and with \(3t\) target variables. The extension degree grows since \(m=o(n^2)\), and \(t\) can be taken as the integer part of \(n-1\) divided by three times this degree. Then \(t^2\ge m\) and the used coordinates cover more than half of the variables. Two subsets suffice to detect all linear multiplier coefficients. The full-column minor has degree at most \(2(m-1)3t\), and the union of failure events over all \(i\) has superpolynomially small probability. Zero rows have probability at most \(mq^{-n}\). In particular all these projected points are nonzero and their squares are independent: any relation between the squares would give a relation with linear multipliers.

**Pure powers.** For fixed \(k\le6\), a uniform \(\ell\) has probability \(q^{-\Omega(n)}\) to satisfy \(\ell^k\in W\) for any fixed \(W\subset S_k\) of dimension \(o(n^k)\). To see this, project to the component of degree one in each of \(k\) balanced variable blocks. The power projects to \(k!\) times the tensor product of its independent block vectors. For a subspace \(U\subset V_1\otimes V'\), put \(U_a=\{b:a\otimes b\in U\}\). Directions \(a\) whose fibre has dimension at least \(u\) span a space of dimension at most \(\dim U/u\): linearly independent directions contribute disjoint spaces \(a\otimes U_a\) to \(U\). Iterating bounds the probability for a random pure tensor. More explicitly, assume the subspace dimension is at most \(4^{-k}\prod_j\dim V_j\), and use \(u=\lceil4^{-(k-1)}\dim V'\rceil\). Heavy directions then span at most a quarter of \(V_1\), while every light fibre has dimension below \(4^{-(k-1)}\dim V'\) and satisfies the induction hypothesis. For \(k=1\) the estimate is immediate by dimension. All statements apply for large \(n\), since the characteristic exceeds six.

Conditioning on the rows other than \(i\), this excludes \(\ell_i^3\) from

\[
W_{ij}=\sum_{p\ne i}\ell_p^2 S_1+\ell_j S_2\ \subset S_3\qquad (j\ne i).
\]

The dimension is at most \((m-1)n+\binom{n+1}{2}=o(n^3)\). It likewise excludes \(\ell_i^4\) from \(U_{ij}=\sum_{p\ne i}\ell_p^3 S_1+\ell_j^2S_2\), excludes \(\ell_i^5\) from \(\sum_{p\ne i}\ell_p^4 S_1\), and excludes \(\ell_i^6\) from the span of the other sixth powers. The union over \(i,j\) has superpolynomially small probability.

**Proof of (3).** Fix \(i\), and apply a cubic differential operator \(P(\partial)\) using only directions in \(H_i\). Its action on the term at \(i\) is \(\ell_i^3 P(\partial)Q_i\). For \(p\ne i\) the term with three derivatives hitting the cube is \(6P(a'_p)Q_p\). Terms with two derivatives hitting the cube are in \(\ell_p S_2\) and their coefficients depend on \(\nabla P(a'_p)\). Terms with at most one hitting the cube are in \(\ell_p^2 S_1\).

Take \(P\) with every value zero and all gradients zero except possibly at one \(j\). The relation then places \(\ell_i^3 P(\partial)Q_i\) in \(W_{ij}\), so \(P(\partial)Q_i=0\). Such symbols span the kernel of the value map. Indeed, the gradient map is onto, and Euler's identity gives \(3P(a'_p)=a'_p\cdot\nabla P(a'_p)\), so any gradient tuple of a symbol in that kernel splits into single-point tuples still in the kernel. The kernel of the gradient map itself is included. By the perfect differential pairing, \(Q_i|_{H_i}\) belongs to the span of the projected cubes. Choose constants \(c_{ij}\) so that \(Q_i=\ell_i R_i+\sum_{j\ne i}c_{ij}\ell_j^3\).

Next choose a cubic symbol with all jets zero off \(j\) and \(P(a'_j)=1\), possible by surjectivity and Euler's identity. The term at \(i\) is now \(6c_{ij}\ell_i^3\). All terms with index \(p\ne i\) lie in \(W_{ij}\), except possibly the contribution \(6Q_j\) from three derivatives hitting the cube at \(j\). This last term is congruent to \(6c_{ji}\ell_i^3\) modulo \(W_{ij}\). It follows that \(c_{ij}+c_{ji}=0\).

The relation reduces to \(\sum_i\ell_i^4 R_i=0\), with \(R_i\) quadratic. Use quadratic symbols on \(H_i\) with values zero except possibly at \(j\). The portion from indices other than \(i\) lies in \(U_{ij}\), so \(P(\partial)R_i=0\). These symbols span all quadratic symbols by independence of the projected squares. The perfect pairing gives \(R_i|_{H_i}=0\), hence \(R_i=\ell_i L_i\) with \(L_i\) linear. If \(L_i\) is nonzero on \(H_i\), differentiate in a direction there where \(L_i\) is nonzero. This places \(\ell_i^5\) in \(\sum_{p\ne i}\ell_p^4 S_1\), a contradiction. All \(L_i\) are therefore proportional to \(\ell_i\); independence of the sixth powers forces them to vanish. This proves (3).

Every syzygy in (3) lifts with its leading terms by replacing \(\ell_j^3\) by \(f_j\) in the skew-symmetric sum. For a degree-six direct representation producing a row of smaller degree, subtract this lifted syzygy. The multipliers now have degree at most two, where (2) applies. Thus every nonzero row in the direct span has a strict representation, and closure under capped multiplication gives \(V_6\) equal to that span. In particular it has no nonzero row of degree at most two.

## What a growing bound needs

At degree six, pairwise Koszul syzygies among the cubic leading forms necessarily enter. A sufficient condition for the affine argument at cap \(D\) is that every homogeneous syzygy in degrees at most \(D\) be generated by Koszul relations, including the leading \(x_j^q\) when the field equations enter the cap. A top cancellation in a direct affine representation is such a syzygy. Replacing the leading forms with the full inputs in its Koszul expression produces an affine syzygy with the same leading terms. Subtracting lowers the representation degree. Iterating gives strict representations, and these are enough to make direct multiples closed under legal multiplication at cap \(D\). It would suffice more generally to lift the leading syzygies by other means.

The first-jet surjectivity argument at degree six cannot be rerun as stated at degree seven. Quartic symbols would need control of second jets, whose dual map uses square generators with quadratic multipliers. That map already has pairwise cancellation relations. The next step is to describe and use the compatibility conditions among those jets.

For \(D<q\), apolarity identifies the dual of the homogeneous degree-\(D\) quotient by the cubes with an interpolation space on the coefficient points, with multiplicity \(D-2\). This gives a geometric formulation for the rank question. A growing-cap estimate must track further overlaps and establish the needed rank under the finite-field law. The constant-cap results leave open a bound of order \(n/\sqrt{m/n}\). [Emsalem and Iarrobino](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/310B3B09C05CD35FCC58D04D1FDBB110/S0010437X97099995a.pdf)
