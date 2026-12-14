# A capped chain lower bound with bounded auxiliary multiplication

Use the [ternary chain](semaev-chain-coefficient-test.md) \(F_2,\ldots,F_r\) in the original coordinates \(x_1,\ldots,x_r\) and auxiliaries \(u_2,\ldots,u_{r-1}\), with finite target \(t\). Include the monic degree-\(N\) grid polynomial on each original coordinate. Work over a field of characteristic different from two and three. For every coordinate \(v\), let \(d_v(e)\in\{0,2\}\) be its assigned individual degree in \(F_e\), equal to two when the coordinate occurs in the source and zero otherwise. Each original coordinate occurs in one source and each auxiliary in two. Use the assigned degrees also after taking a leading face. Write \(\operatorname{NF}_x\) for reduction on the original grid axes only.

A derivation is a directed acyclic graph of linear combinations and coordinate multiplications. Its degree cap applies to each literal row before grid reduction. For each auxiliary \(u_j\) let \(a_j\) be the maximum number of multiplications by \(u_j\) on any directed path. A literal multiplier can be expanded into monomial coordinate multiplications with linear combinations. The depth restriction below is on this expanded derivation.

Set

\[
 H=\lfloor N/3\rfloor,\qquad
 K=\lfloor(r-1)/2\rfloor,\qquad
 \ell=K+1,\qquad D=\ell(H-1)-1.
\]

Assume \(N\ge100r^2\), that the derivation has cap \(D\), and that

\[
 \sum_{j=2}^{r-1}(5+a_j)\le \frac{N}{20r}.
\tag{1}
\]

Then every row \(P\) of total degree at most \(D\) in the derivation has a representation

\[
 \operatorname{NF}_x P=\operatorname{NF}_x\sum_{e=2}^r F_e q_e
\tag{2}
\]

with normal \(q_e\) on the original axes. Each monomial of \(q_e\) has at most \(K\) exponents satisfying \(\alpha_i\ge H-1-d_{x_i}(e)\), and its exponent of \(u_j\) is at most \(4+a_j-d_{u_j}(e)\). For a specific row one may use the maximum path counts terminating at that row.

## The coefficient test with fixed original slots

Choose disjoint sets \(T,U\) of original variables with \(|T|=k\), \(|T|+|U|=\ell\), and \(0\le k\le K\). Take the leading face in the original slots \(U\), using the assigned individual degrees. Geometrically, this is the specialization of each homogenized \(F_e\) at the infinity point of those axes. The test in the remaining original slots \(T\) keeps exponents \(\ge H\) and uses the source degree shifts as in the [rectangular Koszul test](semaev-chain-relation-boundaries.md). Its results are polynomials in the \(m=r-\ell\) other original variables and all auxiliary variables. Give each exterior original output degree bound either \(H-1\) or \(H-2\), and each auxiliary output bound \(B_j\ge4\), where \(\sum_j(B_j+1)\le N/(20r)\). Every module for a subset of sources \(J\) uses these exterior bounds minus the assigned sum \(\sum_{e\in J}d_v(e)\). On an axis of \(T\), its window starts at \(H-\sum_{e\in J}d_v(e)\) and ends at \(N-1\). Multiplication by a source is followed by grid reduction and projection to the destination window. Inputs below the starting exponent cannot enter that window, since their exponent remains below its start before reduction.

The resulting projected Koszul complex is exact in positive degrees. On the elliptic-point pullback, taking the face sets the original points in \(U\) to \(O\). Each factor of a forward signed graph equation still solves for the next auxiliary point with coefficient one or minus one. On each component cut out by choices of forward signs, the final graph equation constrains the sum of the remaining live original points to a fixed lift of \(t\), after orienting them. At least one such original point remains. The filtration therefore uses Cartier graph divisors at each step, including the final one and any repeated graph factors. The projective equations keep their assigned homogenizing degrees even when an affine degree drops. The same induction with the Cartier divisor filtration proves regularity of the projective sequence and that the lower graded components acquire only negative twists by restrictions of nef graph divisors. These are restrictions of pullbacks of point divisors under signed sum maps. As in the original proof, the product abscissa map on the remaining axes is finite flat of degree a power of two and splits cohomology pullback by normalized trace.

On a final graph component, project to the differences among the \(m\) exterior original points. Its fibres have dimension \(k\). The cover of a fibre with tested points \([m]V_i\) and exterior points \(-\sum_i V_i\) gives the same polarization bound as in the rectangular test. In the prefix for \(u_j\), let \(c_j\) count tested live points and \(e_j\) count exterior live points, with the frozen originals contributing zero. In the fibre cover the coefficient vector for \(u_j\) has squared length \(c_j(m-e_j)^2+(k-c_j)e_j^2\le k m^2\). The required strict inequality holds after division by \(m^2\), since

\[
 \frac{k}{m}(H-1)+k\sum_jB_j
 \le H-1+\frac{N}{40}<N-H+1.
\]

Thus the inverse twist on each fibre is ample, with the graph-filtration corrections adding nef classes as before. Serre duality, Mumford vanishing, base change and Leray give vanishing below degree \(k\). The ambient projective-line cohomology is concentrated in degree \(k\) because the exterior assigned sum shifts are at most two on an original axis and four on an auxiliary axis. With Serre duality on the tested axes, the existing grid pairings identify that row of the twisted Koszul resolution with the projected coefficient complex. This proves positive-degree exactness for \(k>0\). For \(k=0\), the ambient terms are concentrated in degree zero and the regular Koszul resolution is enough to give positive-degree exactness.

## Straightening the multiplier witnesses

Fix a representation (2) with auxiliary exponents at most \(B_j-d_{u_j}(e)\). For a monomial of \(q_e\), call an original axis high at threshold \(H-d_{x_i}(e)\), and semi-high at threshold \(H-1-d_{x_i}(e)\). Suppose every monomial has at most \(K\) high axes and that the row degree is at most \(D\). We show that one may arrange at most \(K\) semi-high axes as well, preserving the auxiliary bounds.

Among offending terms with at least \(\ell\) semi-high axes, take the largest number \(k\) of high axes. Fix one of the corresponding high sets \(T\), using any fixed priority among such sets. Select a completion \(U\) of size \(\ell-k\) from the semi-high axes outside \(T\) of one such term. Use the lexicographically smallest increasing list of indices among all completions for this \(k,T\). Let \(i_*\) be the largest index in \(U\).

In the normal row on the right of (2), project to exponents \(\ge H\) on \(T\) and exactly \(H-1\) on \(U\). Every such output monomial would have degree at least \(\ell(H-1)>D\), so the output projection is zero. A term of \(q_e\) that contributes must be high on \(T\) and semi-high on \(U\). This is because multiplying below the source-shifted threshold cannot reach the output threshold even before grid reduction, and grid reduction only lowers the exponent. The term is therefore offending. Maximality of \(k\) excludes a high exponent outside \(T\). On \(U\), the exponents are consequently exactly \(H-1-d_{x_i}(e)\), and attaining output \(H-1\) forces the leading source face in those slots. No wrap occurs on \(U\) or on the exterior axes, since before reduction all their output exponents are at most \(H-1<N\). Moreover, no exterior axis with index less than \(i_*\) can be semi-high in a contributing term. Replacing \(i_*\) by that index would have given a preferred completion. Thus one may impose exterior original output bound \(H-2\) on those axes and \(H-1\) on all other exterior original axes.

The contributing multiplier block is exactly the homological degree-one space of the coefficient test above, with the \(U\)-monomial factors stripped. Its projection vanishes under the joint map. Positive exactness expresses the block as the image of projected pairwise Koszul relations. For the pair indexed by \(e,f\), take a normal representative of its coefficient in the specified window on \(T\) and exterior bounds, and restore the missing \(U\) factor by multiplying by

\[
 \prod_{i\in U}x_i^{H-1-d_{x_i}(e)-d_{x_i}(f)}.
\]

Use this to lift the pair to an ordinary Koszul relation for the full sources, and normal-reduce on the original axes. Subtract the sum of these lifted relations from the witness tuple. In the component for \(e\), the pair multiplies by \(F_f\). On \(U\), the exponents cannot exceed \(H-1-d_{x_i}(e)\), and equality on all of \(U\) uses the leading face of \(F_f\). Projection to high exponents on \(T\) agrees with the prescribed projected pair relation, since the windows use the assigned degree shifts. Thus the whole contributing block is canceled, while the actual row in (2) stays fixed. On any exterior axis, the bounds on the degree-two Koszul coefficients subtract both source shifts. Multiplication then restores only the second shift. This preserves the auxiliary bounds, and keeps every exterior original below the high threshold. At exterior indices less than \(i_*\), it keeps them below the semi-high threshold. All these exponents are below \(N\) on original axes outside \(T\), so no wrap interferes with these bounds.

Any inserted term has high axes contained in \(T\). If it still has \(k\) high axes and is offending, its high set is exactly \(T\). The canceled block includes every term retaining all the selected semi-high slots \(U\). A remaining term must replace at least one such slot in its completion. All available replacements have index greater than \(i_*\), so every such completion is worse in the lexicographic order. Terms with fewer than \(k\) high axes are lower priority regardless of completion. Hence the maximum offending triple of high count, high set and completion strictly decreases. There are finitely many triples. Repeating the operation straightens the tuple and never creates more than \(K\) high axes in any term.

To finish the derivation induction, start with multiplier one for a Semaev source in its own component and zero for a grid equation. These witnesses have the strengthened semi-high condition. At a linear combination take the same combination of multiplier tuples and the coordinatewise maximum of the path allowances. At multiplication by an original coordinate, multiply and normal-reduce the multipliers. Each new high axis had to have been semi-high before the step, including the multiplied axis, because the exponent can rise by at most one. At multiplication by \(u_j\), increase its path allowance by one and keep the original mask. Use \(B_j=4\) plus the current maximum path count. The auxiliary bounds hold at the seeds and are preserved by both types of multiplication and by the straightening. At every resulting row, the unstrengthened high condition suffices to apply the straightening and recover the semi-high condition. This proves (2) and the stated witness bounds.

## Deterministic refutation consequence

Now take a prime-order rational curve and a fixed rational shared grid as in the [fixed-grid residue test](semaev-chain-fixed-grid-residues.md), with \(r<q_E\). If the derived row is \(1\), evaluating (2) on every good forward chain kills all earlier Semaev sources and all grid equations. Thus the multiplier \(q_r\) of the terminal equation satisfies \(f_{\mathbf P}(t)q_r(\mathbf P)=1\) on all good lift tuples. Its shifted semi-high condition implies the ordinary high mask at threshold \(H\), and its auxiliary exponents are bounded by \(B_j=4+a_j\). The residue test uses the same fixed grid and ignores bad tuples by the spare zero of its clearing section. At a target outside the group sumset every terminal denominator on a good tuple is nonzero, so there is no specialization or localization ambiguity in the transfer.

For any derivation satisfying (1), the residue theorem's parameters obey

\[
 D_i\le 2r\sum_j(B_j+1)\le N/10,
 \qquad \tau_i\le 2N/3+N/10,
 \qquad \theta\ge N,
 \qquad M\le N^\ell.
\]

To obtain one probe that applies to all derivations, use the common auxiliary clearing weight on each prefix induced by a fixed vector \((B_j)_j\) satisfying \(\sum_j(B_j+1)\le N/(20r)\). The proof then applies to any derivation with \(4+a_j\le B_j\) axis by axis. In particular take \(B_j=\lfloor N/(20r^2)\rfloor-1\), which is at least four and satisfies the sum condition. If \(J=|x(rC\setminus\{O\})|>2^{r+1}N^K\), the residue test excludes refutations at cap \(D\) with those auxiliary depths at all but \(2N^\ell\) unsatisfiable finite targets. The cap is asymptotic to \(rN/6\) and exceeds both the degree-\(N\) grid seeds and the degree-four chain seeds for growing \(r\).

The common probe statement fixes an auxiliary budget vector before testing the target. For a varying budget vector one can instead apply a union bound over the admissible vectors, or use a common coordinatewise budget when it fits. The conclusion is a refutation-degree lower bound in a derivation model with limited auxiliary multiplication. It does not bound capped derivations that use arbitrary auxiliary multiplication chains, and it imposes no certificate requirement on algorithms outputting a single successful relation.

## Freezing original coordinates and ordered relation search

The same argument gives a branch obstruction for the sparse chain with the stated auxiliary depth constraint. Keep \(r\) sources and their auxiliary positions, but fix any subset of the original labels to rational-grid values and let \(m\) original slots live. Use \(1\le\ell\le\lceil m/2\rceil\), \(K=\ell-1\) and a literal cap \(D<\ell(H-1)\) with the same \(H\) and auxiliary budgets. The source shifts are on the remaining coordinates. In the coefficient test each frozen finite point contributes a constant to the signed graph sums, and a frozen infinity point contributes \(O\). Every forward graph still solves for its output, and a final graph solves for one remaining original point. On each component these constants translate the homomorphisms in the fibre calculation and preserve the numerical bound. If \(k_{\mathrm{test}}\le K\) axes are tested and \(\ell-k_{\mathrm{test}}\) other slots are specialized to infinity, then there are \(m-\ell\ge k_{\mathrm{test}}\) exterior original slots. The exterior bound \(H-1+N/40\) used in the proof is unchanged. The lexicographic straightening therefore works with these parameters, including when a source has lower affine degree after freezing. Specializing ancestor proofs to the branch never increases the cap or any auxiliary path count.

For the resulting multiplier obstruction it is enough to evaluate one family of forward graph paths, with a choice of sign for each frozen point and both orientations available at each live label. This also applies after further fixing any \(j\le b\) original variables to test a derived normal form supported on those axes. Let \(k=m-j\) original slots remain and let \(A\) be the two rational lifts of the shared grid inside the odd-order subgroup. A family with one fixed choice of frozen orientations represents at least \(|(k-1)A|/(r+1)\) nonidentity target points by paths with finite prefixes. To see this, reserve the first unfrozen slot as a buffer. Orient the preceding fixed points successively to keep each prefix nonzero. At each step both signs could fail only if the point were of order two. Fix orientations of the other frozen points arbitrarily. For each value in \((k-1)A\), choose one ordered representation in the remaining live positions. As the buffer varies, each prefix from its position onward forbids at most one buffer value. Include the total sum in that list. From a pool of \(r+1\) allowed buffer points one can choose a point avoiding all forbidden values. The same final target can be obtained from at most \(r+1\) original sums under this rule, since its buffer value determines its original sum. Passing to abscissae loses at most another factor of two.

The [fixed-grid pole clearing and tensor-code argument](semaev-chain-fixed-grid-residues.md) works on this family. For a prefix involving live points, its pole divisor is now the zero of the sum of those live points plus a fixed rational constant. In the theorem-of-the-cube identity, translate any one live factor in that prefix by the constant. This gives the same axis degrees, possibly on different translated axis line bundles. For pair differences choose the shifted pair of nonrational points as before. Translating by rational constants preserves their nonrationality, so these pair divisors still avoid the rational evaluation grid. Prefixes before the first live point were chosen finite and require no pole clearing. The clearing section is therefore nonzero at all good tuples and vanishes on the bad tuples even after multiplying the bounded witness. Each axis uses at most the original pole budget \(N/10\) from clearing and \(2(H-1)\) from a low original exponent. Its tensor-code distance is at least \(N\) on each low axis. The terminal polynomial has degree at most two in the target on each good tuple and is nonzero there by the signed-sum criterion.

Use the clearing factor as a section of the external tensor product of its axis line bundles \(L_i\). A translated axis divisor can meet the evaluation grid, so identify values using a fixed nonzero trivialization of each fibre of \(L_i\) at each lift. Multiplying by an original monomial of exponent \(\alpha_i\) uses the bundle \(L_i(2\alpha_i O)\), with the grid fibre identified using the canonical section of \(\mathcal O(2\alpha_i O)\), which is nonvanishing at every grid lift. A low-axis code is the evaluation of \(H^0(E,L_i(2(H-1)O))\), so every nonzero word in it has the stated distance by its degree bound. Choose a basis starting with that low code and extending it to the full evaluation space. On fibres where the leading coefficient in the first variable is nonzero, a low-leading factor lies in the low code and has at least \(N\) nonzero evaluations; a high-leading factor has at least one. Induction on the leading coefficient in the remaining variables proves the tensor distance. This does not require the affine \(x,y\) basis for the translated axis line bundles.

Consequently, when

\[
 \frac{|(k-1)A|}{2(r+1)}>2^{k+1}N^K,
\]

some nonempty leading Laurent support has fewer than \(N^{k-K}\) cells, by the same incidence argument over \((2N)^k\) signed tuples. The nonzero scalar test on the reciprocal uses at most \(N^\ell\) cells. Counting zeros of both the cleared numerator and the denominator gives at most \(4N^\ell\) exceptional target abscissae for that fixed section. On the other targets, a capped and auxiliary-depth-bounded derivation cannot give a nonzero normal form depending only on those fixed original axes, with no auxiliary variables in the normal form. Such a form would be a nonzero constant on one section. The ordinary mask of the terminal witness survives this specialization and its cleared tensor read would have to vanish. This includes refutations. Counting the denominator roots makes the result applicable also to positive instances and to sections of low-support equations.

Now impose the [structured factor-base work regime](semaev-structured-factor-bases.md#high-yield-forces-the-obstruction-at-every-shallow-branch), including \(D=o(rN)\) and optional \(b=o(r)\). Choose \(\ell>\max(D,N)/(H-1)\) with \(\ell=o(r)\), and a frontier at \(m_0=b+\lceil16(C+1)(\ell+2)\rceil\) live coordinates. For a high-yield base, \(\log |(k-1)A|\ge(k-1)\log N/(4C)\) whenever \(k=m-j\ge m_0-b\). This is sufficient for the last displayed inequality for all large \(r\). Union over sections and at most two rational lifts per abscissa, adding \(O\), gives \(q^{o(1)}\) exceptional point targets at each fixed shallow branch. The low-yield case is unchanged. Hence the same ordered-search and affine-controller proofs give \(q^{1/2-o(1)}\) work for **sparse ternary-chain collectors with the auxiliary path bound in (1)**, capped certified branch pruning, and arbitrary verified witness search inside entered frontier boxes. This is a work bound for successful relation collection in that model. A solver with unrestricted auxiliary multiplication or with target-dependent jumps unsupported by the specified certificates remains outside it.

## The random rational-grid specialization

Uniformly sample \(B\) from the \((q_E-1)/2\) rational abscissae, and independently sample a uniform nonidentity rational target. Put \(M_r=2^r\binom Nr\), assume \(r^2=o(q_E)\) and \(M_r/q_E=O(1)\), and set \(J_0=2^{r+1}N^K\). The probability that \(J\le J_0\) is

\[
 O\left(\frac1{q_E}+\frac{J_0}{M_r}\right).
\]

To see this, orient each base point independently and count the \(M_r\) signed vectors supported at \(r\) distinct labels. A given vector has zero sum with probability \(O(1/q_E)\). For two vectors other than global sign copies, equality of their sums up to sign has probability \(O(1/q_E)\). In both assertions, the relevant at most \(2r\) points are distributed as independent uniform cyclic-group points conditioned to be nonzero and distinct up to sign. This conditioning has constant probability, and each required sum equality before conditioning is a nontrivial linear equation with an invertible coefficient. Hence with probability \(1-O(1/q_E)\) at least \(M_r/2\) vectors give nonzero sums. Writing \(n_t\) for their multiplicities by target abscissa, the expected value of \(\sum_t n_t^2\) is \(O(M_r+M_r^2/q_E)\). If \(J\le J_0\) and at least \(M_r/2\) vectors give nonzero sums, Cauchy–Schwarz gives \(\sum_t n_t^2\ge M_r^2/(4J_0)\). The claimed probability follows by Markov's inequality.

Together with the fixed-grid exclusion and the uniform auxiliary budget above, this gives the joint probability bound

\[
 \Pr(\text{unsatisfiable target and a refutation at cap }D
     \text{ with those auxiliary depths})
 = O\left(\frac1{q_E}+\frac{2^{r+1}N^K}{M_r}+\frac{N^{K+1}}{q_E}\right).
\]

At \(N=r2^{r-1}\) this is \(2^{-\Omega(r^2)}\) under the stated rational density bound. The joint event already restricts to unsatisfiable instances. A conditional probability given unsatisfiability would divide by that event's probability.
