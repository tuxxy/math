# Conditioning on a rational Semaev relation

Let \(E/\mathbb F_p\) be a smooth short Weierstrass curve with \(p>3\) and odd prime group order \(Q=\#E(\mathbb F_p)\). Write

\[
A=x(E(\mathbb F_p)\setminus\{O\}),\qquad M=|A|=(Q-1)/2.
\]

There is no rational point of order two, so each abscissa in \(A\) has exactly two lifts, both rational. Set \(N=r2^{r-1}\), let \(B\) be a uniform \(N\)-element subset of \(A\), and independently choose \(T\) uniformly in \(E(\mathbb F_p)\setminus\{O\}\). The summation-polynomial target is \(t=x(T)\), uniform on \(A\). Define the rational density

\[
\lambda=\frac{2^r\binom Nr}{Q-1}
       =(1+O(r^2/N+1/Q))\frac{(2N)^r}{r!Q}.
\]

Assume \(r\to\infty\) and \(\lambda=O(1)\). In particular \(p=\Omega(2^{r^2})\), by Hasse's bound, \(r!\le r^r\), and \(N=r2^{r-1}\). We use \((a)_j=a(a-1)\cdots(a-j+1)\).

## First moment and second factorial moment

Let \(Z\) count unordered sets of \(r\) points of \(E(\mathbb F_p)\setminus\{O\}\) with distinct abscissae in \(B\) and sum \(T\). Each point in the set already records the sign of its lift.

There are \(2^r(M)_r\) ordered point tuples with distinct abscissae. At most \(Q^{r-1}\) sum to \(O\), since the first \(r-1\) points determine the last. For each of the others the probability of matching \(T\) is \(1/(Q-1)\), and the probability that all labels lie in \(B\) is \((N)_r/(M)_r\), independently. Divide by \(r!\) to remove ordering. Since \(2^r(M)_r=Q^r(1+O(r^2/Q))\), this proves

\[
\lambda(1-O(1/Q))\le \mathbb E Z\le\lambda.
\]

For \(\mathbb E[Z(Z-1)]\), consider two ordered tuples that represent distinct unordered point sets. If they share \(h\) abscissae, choose the matched positions and their bijection in \(\binom rh^2h!\) ways. Each matched pair of points is equal or opposite, giving at most \(2^h\) choices of signs. Once the matching and signs are fixed, equality of the two sums is a linear equation on \(2r-h\) group points. Its coefficients lie in \(\{0,\pm1,\pm2\}\). They are all zero only when \(h=r\) and every matched pair is equal, which gives the same unordered set. Every other equation has an invertible coefficient in the group of odd prime order, so it has at most \(Q^{2r-h-1}\) assignments. This upper bound allows assignments that fail the distinctness requirements. Every valid assignment contributes independently a grid inclusion factor \((N)_{2r-h}/(M)_{2r-h}\) and a target match factor at most \(1/(Q-1)\). Therefore

\[
\mathbb E[Z(Z-1)]
\le \frac1{(r!)^2(Q-1)}\sum_{h=0}^r
 \binom rh^2h!2^h Q^{2r-h-1}\frac{(N)_{2r-h}}{(M)_{2r-h}}.
\]

Use \((N)_j/(M)_j\le (N/M)^j\). On dividing the right side by \(((2N)^r/(r!(Q-1)))^2\), the factor from \(Q/(Q-1)\) is \(1+O(r/Q)\), and the remaining sum is bounded by

\[
\sum_{h=0}^r \binom rh^2h! N^{-h}\le \exp(r^2/N).
\]

It follows that \(\mathbb E[Z(Z-1)]\le \lambda^2(1+O(r^2/N+r/Q))\).

## Repeated labels and uniqueness

Let \(W\) count abscissa multisets with a repeated label that admit a rational lift with sum \(T\). For a fixed grid, a multiset with \(j\) distinct labels is specified by choosing the \(j\) labels and assigning a positive multiplicity to each. Any given multiset has at most \(2^r\) possible sums. Hence, uniformly in the grid,

\[
\mathbb E W\le \frac{2^r}{Q-1}\sum_{j=1}^{r-1}\binom Nj\binom{r-1}{j-1}
\le \lambda\left(\exp\left(\frac{r^2}{N-r+1}\right)-1\right)=O(\lambda r^2/N).
\]

The second inequality uses \(\binom N{r-h}/\binom Nr\le (r/(N-r+1))^h\). The rational grid has no mixed rational and nonrational lifts because both lifts of every grid label are rational.

Write \(H=\{Z+W>0\}\) for the event of a usable rational relation. Cauchy–Schwarz gives

\[
\Pr(H)\ge \Pr(Z>0)\ge \frac{(\mathbb E Z)^2}{\mathbb E Z+\mathbb E[Z(Z-1)]}
\ge (1-o(1))\frac{\lambda}{1+\lambda}.
\]

When \(\lambda=o(1)\), the upper bound \(\Pr(H)\le \mathbb E Z+\mathbb E W\) gives \(\Pr(H)=(1+o(1))\lambda\). In that regime,

\[
\Pr(Z\ne1\text{ or }W>0\mid H)
\le \frac{\tfrac12\mathbb E[Z(Z-1)]+\mathbb E W}{\Pr(H)}
=O(\lambda+r^2/N).
\]

On \(H\cap\{Z=1,W=0\}\), the grid zeros of \(S_{r+1}(X,t)\) are exactly the permutations of one list of \(r\) distinct abscissae \(b_1,\ldots,b_r\). The signed-sum criterion yields sum \(T\) or \(-T\) for a grid zero, and negating every lift turns the latter into a sum \(T\). With \(h(U)=\prod_{i=1}^r(U-b_i)\), the split grid quotient therefore shows that each \(h(X_i)\) and their sum \(R_h=\sum_i h(X_i)\) belong to the Semaev grid ideal. This supplies a low-degree ideal consequence on successful samples.

## Relation yield on a fixed sampled grid

For a fixed rational grid let \(Z_0(B)\) count unordered signed sets with distinct abscissae that sum to \(O\). Then \(\mathbb E[Z\mid B]=\lambda-Z_0(B)/(Q-1)\). The first-moment proof gives \(\mathbb E_B[Z_0(B)/(Q-1)]=O(\lambda/Q)\). For each grid, the pointwise inequality \(\mathbf 1_{Z>0}\ge Z-Z(Z-1)/2\) gives

\[
\Pr(H\mid B)\ge \lambda-\frac{Z_0(B)}{Q-1}-\frac12\mathbb E[Z(Z-1)\mid B].
\]

The expected deficit on the right is \(O(\lambda/Q+\lambda^2)\). Thus for any \(\epsilon>0\), the chance of a grid with \(\Pr(H\mid B)<(1-\epsilon)\lambda\) is \(O((\lambda+1/Q)/\epsilon)\) by Markov's inequality. On every grid the repeated-label estimate gives \(\Pr(H\mid B)\le(1+O(r^2/N))\lambda\). In the dilute regime, the hit probability for fresh uniform rational targets on a typical fixed grid is therefore \((1+o(1))\lambda\).

## The coefficient determinant after conditioning

Use the readout determinant from the manuscript at arity \(s\), where \(s=r\) or \(s=r-2\lfloor r/4\rfloor\), and keep the original grid size \(N\). Put

\[
d_s=2^{s-1},\quad K_s=\lfloor(s-1)/2\rfloor,\quad \ell_s=K_s+1,\quad
u_s=s^4,\quad b_s=u_s+1,\quad n_s=N-sb_s.
\]

The deterministic coefficient test and support invariant use \(N\) and \(d_s\) separately. Their window has threshold \(N/2-2d_s+1\), at most \(n_s\) here, and the invariant applies below \(D_{0,s}=(K_s+1)(N/2-d_s)\). In the determinant specialization one needs enough distinct labels for the blocks and the reserves, characteristic larger than \(s\), and the signed-sum property at arity \(s\). The nonzero determinant argument applies with these parameters, including when \(N>s d_s\). On its good event, no \(R_a=\sum_{i=1}^s a(X_i)\) for \(0\ne a\in\mathbb F_p[U]\) of degree at most \(u_s\) has a masked witness.

Randomly order the grid to assign labels to the \(b_s\) blocks and the \(n_s\) reserves. The determinant degree is at most

\[
\delta_s=b_s\big((N+d_s)(n_s+1)^{\ell_s}+\ell_s N^2+u_s\big).
\]

In this estimate a source evaluation uses parameter degree at most \((s+1)d_s\le N+d_s\). Exposing labels one at a time leaves at least \(M-N+1\) choices for each label and \(M\) choices for the independent target. The polynomial sampling bound applies by induction on the last variable, using its nonzero leading coefficient for the preceding variables. Each test tuple has at most \(d_s\) source-zero target abscissae. Its finite signed sums also show directly that its source specialization in the target is a nonzero polynomial. Thus the probability that the determinant vanishes or that a test tuple is a source zero is at most

\[
\Delta_s=\frac{\delta_s}{M-N+1}
         +\frac{d_s b_s(n_s+1)^{\ell_s}}{M}
       =O\left(\frac{\operatorname{poly}(r)N^{\ell_s+1}}p\right).
\]

Since \(Q\asymp p\) and \(\Pr(H)\gtrsim\lambda\) at bounded density, the conditional failure is bounded by

\[
\frac{\Delta_s}{\Pr(H)}
 =O\left(\frac{\operatorname{poly}(r)r!}{2^r N^{r-\ell_s-1}}\right)
 =2^{-\Omega(r^2)}.
\]

This estimate is uniform as \(\lambda\) tends to zero. If a statement about the capped derivation space fails for an unordered grid, every choice of ordering for the readouts must fail to certify it, so the bound for a random ordering also bounds failure of that statement on unordered grids. The conditional readout bound concerns explicit derivations of ideal consequences. Outputting a point tuple with verified sum does not by itself provide such a derivation.

## Variant using the manuscript's full-field grid

If \(B\) is instead uniform among the \(N\)-element subsets of \(\mathbb F_p\), keep \(T\) rational and nonidentity as before. This is the manuscript's sampling law conditioned on \(t\in A\). Replace the inclusion factors by \((N)_j/(p)_j\), put \(\lambda_0=N^r/(r!p)\), and assume \(\lambda_0=O(1)\). The same ordered counts, with \(Q/p=1+O(p^{-1/2})\), give

\[
\mathbb E Z=(1+o(1))\lambda_0,\qquad
\mathbb E[Z(Z-1)]\le (1+o(1))\lambda_0^2.
\]

For the factorial moment, the summand relative to \(\lambda_0^2\) is bounded by \((1+o(1))\binom rh^2h!(2/N)^h\), whose sum is at most \((1+o(1))\exp(2r^2/N)\).

An abscissa outside \(A\) has its two lifts in the Frobenius anti-invariant group \(E^-\). That group and the rational group meet only at \(O\) and each has size at most \(L=p+1+2\sqrt p\). A tuple with distinct labels and at least one anti-invariant lift can sum to a nonidentity rational target only if its anti-invariant part sums to \(O\). For each of at most \(2^r\) type patterns with both types, the other points determine a chosen anti-invariant point. There are at most \(L^{r-1}\) assignments. Dividing by \(r!\), multiplying by \((N)_r/(p)_r\), and matching \(T\) bounds the expected number of unordered signed point sets of this type by \(O(\lambda_0 2^r/p)\). The same bound applies to the expected number of abscissa multisets they represent.

For a repeated multiset with \(j<r\) labels and multiplicities \(m_i\), absorb signs into the point lifts. The number of nonnegative signed coefficient profiles is at most \(\prod_i 2^{m_i-1}=2^{r-j}\). Fix one profile. If all active lifts are rational, there are at most \(L^j\) assignments, allowing any field label at inactive positions. If there are active lifts of both types, choose a type pattern and an active anti-invariant position. The other lifts determine a multiplication equation at this position with nonzero coefficient at most \(r\), whose fibre has at most \(r^2\) points. This contributes at most \(2^j r^2 L^{j-1}\) assignments. A profile with only active anti-invariant lifts, or no active lifts, cannot sum to \(T\). Since \(2^r r^2/L=o(1)\), counting all multiplicity profiles gives an expected number of repeated solution multisets at most

\[
O\left(\frac1p\sum_{j<r}\binom{r-1}{j-1}\frac{N^j}{j!}\,2^{r-j}\right)
=O(\lambda_0 r^2/N).
\]

Here \((N)_j/(p)_j\le(N/p)^j\) and \((L/p)^j=1+o(1)\), uniformly for \(j\le r\). The same estimates bound repeated rational solutions, while mixed lifts matter when identifying the full grid zero set. At dilute density the usable-relation event still has probability \((1+o(1))\lambda_0\). Conditional on this event the probability that the full grid zero set fails to be a single distinct permutation orbit is \(O(\lambda_0+r^2/N+2^r/p)\). Use \(p-N+1\) choices for the ordered grid labels and \(M\) choices for the independent target in the determinant estimate. The ratio \(\Delta_s/\lambda_0\) remains \(2^{-\Omega(r^2)}\).

The fixed-grid yield estimate also transfers. Put \(J=|B\cap A|\). Its hypergeometric variance is at most \(N\), so \(|J-NM/p|\le N^{3/4}\) except with probability \(O(N^{-1/2})\). On this event the fixed-grid density \(2^r\binom Jr/(Q-1)\) is \((1+o(1))\lambda_0\), since \(r(N^{-1/4}+p^{-1/2})\to0\). The unconditional zero-sum and factorial-moment bounds still give an expected deficit \(O(\lambda_0/p+\lambda_0^2)\), so Markov's inequality gives the lower yield on a typical grid. For the upper yield, apply the rational repeated-label bound with \(J\) in place of \(N\). Thus a typical fixed full-field grid also has conditional rational-target hit probability \((1+o(1))\lambda_0\) at dilute density.
