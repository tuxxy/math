# Segmented coefficient tests for Semaev chains

Let \(F_2,\ldots,F_r\) be the ternary chain, with monic degree-\(N\) grid equations on the original variables. Let \(J\subseteq\{2,\ldots,r-1\}\) be a fixed set of cut indices. A cut at \(j\) is the prefix auxiliary \(u_j\) at the boundary between original positions \(j\) and \(j+1\). The cuts partition the original coordinates into consecutive segments. We give an exact coefficient test that does not charge the exterior degrees on cut auxiliaries. It yields capped straightening with unrestricted multiplication by those auxiliaries, provided the other multiplications fit local budgets and each segment is sufficiently long.

## The segmented coefficient theorem

Use the [rectangular windows](semaev-chain-relation-boundaries.md) with common tested twist \(-A\), where \(A=N-H+1\), and with the assigned shifts of individual source degrees. A set of original slots can be fixed at finite values or at infinity, as in the [leading-face argument](semaev-chain-bounded-auxiliary-replay.md). In segment \(s\), let \(k_s\) be the number of tested live originals and \(m_s\) the number of exterior live originals. Whenever \(k_s>0\), assume \(m_s>0\). For a noncut auxiliary \(u_j\) internal to segment \(s\), let \(c_j,e_j\) be the numbers of tested and exterior live slots of this segment up to position \(j\). Use exterior bounds \(B_{x_i}\ge2\) and \(B_{u_j}\ge4\), including at cuts. A sufficient condition for positive-degree exactness of the projected Koszul complex is, for each segment with \(k_s>0\),

\[
 A m_s^2 > k_s\sum_{i\text{ exterior in }s} B_{x_i}
 +\sum_{j\text{ internal to }s} B_{u_j}
      \big[c_j(m_s-e_j)^2+(k_s-c_j)e_j^2\big].
\tag{1}
\]

In particular there is no upper bound on \(B_{u_j}\) for \(j\in J\).

**Proof.** After pulling back to elliptic points and passing to a final signed graph component, absorb the signs into the live original points. In each auxiliary prefix the oriented prefix sum is then computed using those points plus constants from the fixed slots. The graph component imposes one constraint on the total sum, with target a fixed lift of \(t\). Its graph-divisor filtration and assigned source degrees are as in the leading-face proof. In particular any repetitions of signed factors after specialization are taken with multiplicity.

For each nonempty segment with \(k_s=0\), take its full exterior point tuple as base data. On the other segments take all but one of their segment sums, and in each such segment take the differences between its exterior points and one distinguished exterior point. Empty segments contribute fixed sums and require no base data. The global total constraint determines the sum in the last segment having a tested point. The projection is a translate of a split homomorphism with connected fibres. To obtain a section, set the distinguished exterior point zero in each tested segment and use one tested point there to complete the segment sum. If there are no tested points at all, ambient cohomology in degree zero already proves the exactness.

The positive-dimensional fibre is the product over the tested segments. In segment \(s\) it has dimension \(k_s\). Cover this factor by \(E^{k_s}\) with tested points \([m_s]V_i\) and all exterior points \(-\sum_i V_i\), up to a translate. Every cut auxiliary is constant on the fibre, since the base fixes the segment sums. Each noncut auxiliary is, up to translation and sign, an internal prefix sum in its own segment. Its coefficient vector on the indicated cover has squared length \(c_j(m_s-e_j)^2+(k_s-c_j)e_j^2\). The same polarization estimate as in the rectangular test therefore bounds the pullback of the inverse twist by the positive product polarization in that segment when (1) holds, plus a nef class. The cut auxiliaries contribute trivial numerical classes on the fibre. The signed graph-filtration twists add nef classes to the inverse, including those that involve several segments. The inverse line bundle is ample on the entire product fibre. Serre duality, Mumford vanishing, base change and Leray give vanishing below \(\sum_s k_s\) on the graph component and hence on the chain scheme by the same filtration and split trace. The ambient cohomology and grid pairings identify that row with the projected Koszul complex, as in the rectangular test. This proves the claimed exactness.

## Capped replay with arbitrary exponents at the cuts

Let \(n_s\) be the number of live original slots in segment \(s\) before the coefficient tests. Choose \(1\le\ell_s\le\lceil n_s/2\rceil\) for each nonempty segment, and put \(K_s=\ell_s-1\) and \(H=\lfloor N/3\rfloor\). Assume \(N\ge100r^2\), and impose the literal cap

\[
 \deg P<\min_s \ell_s(H-1).
\tag{2}
\]

For each noncut auxiliary \(u_j\), let \(a_j\) be the maximum number of coordinate multiplications by \(u_j\) along a directed derivation path. Require in each segment

\[
 \sum_{j\text{ internal to }s}(5+a_j)\le\frac{N}{20n_s}.
\tag{3}
\]

There is no path bound at cuts. Then every derived row has a multiplier tuple for the full sources, modulo the original grid polynomials, with the following properties. In every monomial of the multiplier of source \(e\), the number of original exponents \(\alpha_i\ge H-1-d_{x_i}(e)\) in segment \(s\) is at most \(K_s\). For a noncut \(u_j\) the exponent is at most \(4+a_j-d_{u_j}(e)\). There is no degree claim on the multiplier in a cut auxiliary.

To prove this, use the same source-shifted high and semi-high thresholds as in the bounded replay proof. A literal multiplication by an original coordinate can increase the semi-high count by at most one, in that coordinate's segment. Each segment's true high count remains at most \(K_s\), by the strengthened condition before multiplication. A multiplication by a cut auxiliary only raises the working exterior degree bound at that cut. In particular it leaves the original masks and all noncut bounds unchanged. At a linear combination take coordinatewise maxima of the working bounds. All working cut degree bounds remain finite along a finite proof.

For straightening, pick an offending multiplier monomial with maximal total number of high positions. Fix its full set \(T\) of high positions, using any fixed priority among equally large high sets. Among offending terms with that high set maximize the total number of semi-high positions. Take \(U\) to be all its semi-high positions outside \(T\), and use a fixed priority if there is more than one such maximal completion. Test output exponents \(\ge H\) on \(T\) and exactly \(H-1\) on all of \(U\). The degree projection is zero by (2), since some segment supplies at least \(\ell_s\) selected positions. Any contributing monomial is high on \(T\) and semi-high on \(U\), so it is offending in that same segment. It has no additional high or semi-high positions by the two maximality conditions. It follows that the exponents on \(U\) are exactly the semi-high thresholds, and that on all exterior original axes the output bound can be taken to be \(H-2\). There is no wrap on \(U\) or those exterior axes. On \(U\) the exact coefficients consequently take the assigned leading faces of the sources.

Every segment contains at most \(\ell_s\) selected positions in \(T\cup U\), and at most \(K_s\) high ones. Thus \(m_s\ge k_s\) in every tested segment. With auxiliary allowances \(B_j=4+a_j\) for noncuts, the ratio of the right side of (1) to \(m_s^2\) is bounded by

\[
 \frac{k_s}{m_s}(H-2)+k_s\sum_{j\text{ internal to }s}B_j
 \le H-2+\frac{N}{40}<A.
\]

The projected block is therefore a projected pairwise Koszul relation. Lift it by multiplying its \(e,f\) pair coefficients by \(\prod_{i\in U}x_i^{H-1-d_{x_i}(e)-d_{x_i}(f)}\), then restoring the full source equations. The same source-shift check shows that the lift cancels the entire projected block. A correction has no high index outside \(T\) and no semi-high index outside \(T\cup U\). If it retains all these selected positions with their respective statuses, it is in the canceled block. Any remaining offending correction has either fewer high positions or the same high set and fewer semi-high positions. Thus the lexicographic priority of the maximum offending pattern decreases. The correction never creates a new semi-high position outside those of the selected offending term, so in each segment the ceiling of \(\ell_s\) continues to hold throughout the straightening. This proves termination and recovery of the original semi-high masks. The exterior shifts preserve the working auxiliary allowances, including the arbitrarily large ones at cuts. Induction over the derivation now proves the stated representation.

## Fixed-grid obstruction after the last cut

Suppose the rational factor base lies in an odd prime-order group of size greater than \(r\). If the last cut is at \(c\), fix each still-live original coordinate of index \(i\le c\) to a factor-base label. Orient these labels and any already frozen labels with \(i\le c\) sequentially to keep each prefix nonzero. At every step at most one sign gives zero since the summand has odd order. This makes all cut auxiliaries constant on the selected family of rational forward paths. With no cuts take \(c=0\). Write \(n\) for the number of live slots in the last segment before any additional specialization. On the last-segment family the multiplier of the terminal equation retains the last segment's ordinary mask with parameters \(H,K_s\). Earlier auxiliaries are constants and the noncut auxiliaries within the last segment retain (3).

The [fixed-grid test with translated prefix divisors](semaev-chain-bounded-auxiliary-replay.md) now applies to the last segment only. Its common clearing section is a section of a product of possibly translated axis line bundles. The summed pole overhead on each live axis is at most \(2n\sum_j(B_j+1)\le N/10\), by (3). The code minimum distance is at least \(N\) per low axis, and the probe uses at most \(N^{\ell_s}\) cells. The initial fixed prefix contributes a constant to all internal prefix sums. The same last-segment buffer argument gives at least \(|(n-1)C|/(2(r+1))\) pole targets, where \(C\) consists of both rational lifts of the shared grid. Hence, if

\[
 \frac{|(n-1)C|}{2(r+1)}>2^{n+1}N^{K_s},
\]

one such probe excludes refutations at the cap (2), with no multiplication-depth bound at the specified cuts, at all but \(4N^{\ell_s}\) finite target abscissae. Its denominator roots are included in this count, so on its domain it also excludes auxiliary-free certified rows made into nonzero constants by additional specialization, as long as the remaining last-segment expansion suffices. For \(O(1)\) predetermined cuts separated by \(\Omega(r)\) live positions one can choose every \(\ell_s=\Omega(r)\), giving a cap of order \(rN\) that exceeds the grid seed degree for growing \(r\). For short segments (2) may fall below the seed degree. Branches that freeze too many positions in a single segment also need a separate treatment.

## Actual rank failure at adjacent heavy cuts

There is an obstruction to allowing all heavy bounds in the same rectangular test with otherwise unchanged hypotheses. Take \(r=4\), test only \(x_3\), and let \(B_{u_2}=B_{u_3}=B\) tend to infinity. Write \(Z\) for the projective chain and \(f:Z\to(\mathbb P^1)^2\) for projection to the two auxiliary abscissae. Over the geometric generic point of the base the fibre has the product form

\[
 V(S_3(x_1,x_2,u_2))\times V(S_3(u_2,x_3,u_3))\times V(S_3(u_3,x_4,t)),
\]

where the first factor is a nonempty curve and the other factors are nonempty finite schemes. The tested negative twist on \(x_3\) restricts to a line bundle on a finite scheme, and all other original twists are nonnegative. Their external product has nonzero \(H^0\) on the generic fibre. If \(L\) denotes this original-coordinate line bundle on \(Z\), then \(f_*L\) is a nonzero coherent sheaf. For large \(B\) its twist by \(\mathcal O(B,B)\) is globally generated and has nonzero global sections. The projection formula gives

\[
 H^0(Z,L\otimes f^*\mathcal O(B,B))\ne0.
\]

With one tested coordinate this cohomology is homological degree one of the projected Koszul complex. Thus the multiplier kernel modulo projected Koszul relations is nonzero for sufficiently large adjacent auxiliary bounds. A segmented argument can permit separated large budgets because every tested segment retains an exterior live slot. The example explains why parking two adjacent heavy auxiliaries in the base does not prove a fully uniform test. Extending the work lower bound to chains with arbitrary auxiliary multiplication still requires controlling this case or using a different proof invariant.

There is an explicit dimension bound at auxiliary degrees of order \(N\). Set \(B_{x_1}=B_{x_2}=B_{x_4}=2\), \(A\ge2\) and \(B\ge4\). Let \(i_2,i_3,i_4\) be membership indicators for a subset of the sources in the Koszul complex. The dimension contribution of its summand is

\[
 (A-1+2i_3)(3-2i_2)^2(3-2i_4)
 (B+1-2i_2-2i_3)(B+1-2i_3-2i_4).
\]

For fixed \(i_3\), the alternating sum over \(i_2,i_4\) is the corresponding \(A-1+2i_3\) times \(f(B+1-2i_3)\), where \(f(z)=(8z+2)(2z+2)\). Since the ambient cohomology is concentrated in degree one, the chain complex has zero homology in degrees two and three by the regular Koszul resolution. Its degree-one homology therefore has dimension at least the negative Euler sum

\[
 (A+1)f(B-1)-(A-1)f(B+1)
 =32B^2-(64A-40)B-40A+40.
\]

At \(B=2A\) this is \(40(A+1)\), and it increases for larger \(B\). Thus the rank failure already occurs at the finite auxiliary budget \(B=2A\), uniformly for the grid and finite target.
