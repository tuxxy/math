# First-order rank defects are rare

## Statement

Fix \(k\ge 1\) and \(a\ge 0\). Let \(A\) have independent uniform entries in the prime field \(\mathbb F_q\), with \(q=n^{\kappa+o(1)}\) and \(\kappa>0\). Assume \(m/n\to\infty\) and \(m=o(n^3)\). Use the [face spaces and rank test](rank-reduction.md) with \(s=k+3\), \(R=\lfloor n/(768000\cdot 2^s s)\rfloor\) and at most \(n^k\) marks of size \(s\).

For all sufficiently large \(n\), the probability that **some** permitted family of marks, offset \(b\) and scale \(x\in(\mathbb F_q^\times)^n\) gives a rank defect at \(j=1\) is at most \(n^{-a}\). In particular this holds at \(m=\lfloor n^3/\log n\rfloor\). The quantifier over the marks is inside the event, so the marks may be selected after seeing the entire matrix.

The Lean proofs are [first_rare and gap_first_rare](FirstRank.lean). The event concerns a single multiplier order. The proof-size question requires every order through \(k\).

## The four-coordinate test

For the order-one multiplier table \(c\), set \(u_i=x_i^{-1}c_{\{i\}}\), and write \(A_i\) for column \(i\). A cancellation implies, on every live four-set \(I\),
\[
 \sum_h\sum_{i\in I} u_i(h) \prod_{\ell\in I\setminus\{i\}} A_\ell(h)=0 .
\]
This follows by dividing the alternating face coefficient by \(6\prod_{i\in I}x_i\). All offsets disappear. The left side is symmetric and linear separately in each paired column \((A_i,u_i)\). Call a matrix rigid if these equations on all distinct quadruples force \(u=0\). [FourSlots](FourSlots.lean) checks both the cancellation and the multilinear identities.

On the [tensor distance event](DistanceLaw.lean), any nonzero cancellation giving a defect has at least \(\lfloor n/4\rfloor\) active indices. Otherwise all of them fit inside the excluded set in [Fall.spread](Fresh.lean).

### Discarded tests

Only \(O_k(n)\) sets of size three or four can have load at least \(R^{k-1}\). The total load over all sets is \(2^s|H|\), and \(R=\Theta_k(n)\). Every nonlive four-set contains such a heavy set, since all pairs survive. Each heavy set has at most four elements. Delete the vertices of large incidence degree from the active set and take a maximal subset of the remainder containing no heavy set. The deleted fraction is small, and each selected vertex accounts for at most a constant number of remaining vertices by maximality. This gives a completely live subset of active indices of size at least \(c_k n\) for some \(c_k>0\). See [CleanSet](CleanSet.lean) and [SmallHoles](SmallHoles.lean).

It remains to show that with high probability every such large subset contains enough columns to contradict the cancellation.

## A rigid specialization

Use the original [tripartite degree-four witness](../TernaryLWEDense.lean). In \(w=O_\kappa(m^{1/3})\) variables there are linear forms \(L_h\) such that an ordinary relation
\[
  \sum_h M_h(y)L_h(y)^3=0
\]
with homogeneous linear multipliers forces all \(M_h=0\). Indeed, at order one the only possible boundary terms in the degree filtration are constants. The linear multipliers vanish at zero. Applying coordinate functionals gives the same conclusion for multipliers over a finite extension.

Take **five copies** of the witness columns. Pick any four distinct copies and contract the four slots against the same \(y\). All original tests used in the contraction are on distinct coordinates. We obtain the displayed relation with each \(M_h\) equal to the sum of its multipliers in the four copies. The five sums obtained by omitting one copy at a time all vanish. Subtracting them shows all copies agree, and four is invertible. Every multiplier vanishes. This proves rigidity in \(t=5w\) coordinates. See [RepeatWitness](RepeatWitness.lean).

## Uniformity over large subsets

Take a constant extension degree \(b_0\) such that \(Q=q^{b_0}\ge n^{10}\) eventually. Here \(b_0\) is unrelated to the offset. In any fixed subset of size at least \(c_k n\), form \(N=\Theta_{k,\kappa}(n)\) disjoint groups of \(b_0\) original columns, chosen independently of their values. Combine the columns in each group with the weights of a field basis. The \(N\) packed columns are independent uniform vectors over \(\mathbb F_Q\). The change of coordinates is bijective when the unused columns are retained.

Apply the same packing to the multipliers. If all the original indices are active, each packed multiplier is nonzero by linear independence of the basis over the prime field. Four distinct groups have disjoint supports, so the four-coordinate equations persist. Thus there cannot be a rigid selection of \(t\) packed columns. [SampledCopies](SampledCopies.lean) verifies this implication even for coefficients depending on the full sample.

We bound the probability of having no rigid selection. From any rigid matrix with \(t\) columns, replacing a specified column preserves rigidity outside the zero set of a nonzero polynomial of degree at most \(3tm\). The coefficient matrix of the test has \(tm\) multiplier columns and polynomial entries of degree at most three. A left inverse at the starting matrix gives a square determinant that is nonzero there. Consequently a fresh column fails with probability at most \(3tm/Q\le n^{-4}\). [ColumnGuard](ColumnGuard.lean) proves this estimate.

Start with the rigid specialization. Take a maximal partial replacement of its columns by distinct sampled columns that retains rigidity. If it is incomplete, some remaining slot rejects every unused column. To count this event, fix an injection of the \(t\) slots into the \(N\) positions, a subset of slots already replaced, and one slot to try. The injection extends the partial assignment. Expose all \(t\) reserved positions. Each of the remaining \(N-t\) independent columns must fail in the designated slot. Summing over choices bounds the probability by
\[
 N^t\,2^t\,t\,n^{-4(N-t)}\le n^{-N}
\]
for sufficiently large \(n\), since \(4t\le N\) eventually. The counting argument in [Amplify](Amplify.lean) applies to any property with a starting witness and a uniform one-column replacement estimate. It does not condition on the random choice of a maximal replacement.

Finally, \(2^n n^{-N}\le n^{-a-1}\) eventually. This pays for all candidate subsets, including the one extracted from an adaptive family of marks. Add the exceptional probability from the tensor estimate. [ActiveRate](ActiveRate.lean), [ActiveLaw](ActiveLaw.lean) and [FirstRank](FirstRank.lean) prove the finite counts and asymptotic bounds.

## Why the same mark size fails at order two

At order two we need five-coordinate tests. The following permitted family leaves no complete subset large enough even to distinguish unshifted cubic combinations. Let \(n=t^6\), partition the coordinates into \(t^5\) blocks of size \(t\), and take all internal five-sets. There are at most \(t^{10}\le n^2\). For any fixed \(k\ge2\), mark every \((k+3)\)-set containing such a five-set. There are at most \(n^k\) marks. Each internal five-set has load at least \(\binom{n-5}{k-2}\ge R^{k-2}\) for large \(n\), so it is discarded.

Every subset \(S\) whose five-sets are all live has at most four coordinates per block. For \(t\ge32\),
\[
 |S|^3 \le (4t^5)^3 < \lfloor n^3/\log n\rfloor=m .
\]
Even the ordered cubic tensor on \(S\), allowing repeated coordinates, maps an \(m\)-dimensional space into fewer than \(m\) coordinates. It cannot be injective. See [CleanBarrier](CleanBarrier.lean) and [order_two_barrier](OrderTwo.lean).

This construction limits the complete-subset proof. It supplies neither a defect on the full collection of surviving tests nor a short polynomial-calculus proof. It also makes no claim that a short proof actually produces this particular family of marks.

## Estimate with the original mark size

[reduce_higher](FirstRank.lean) removes order one from the [earlier reduction](RankReduction.lean). For every fixed \(k\ge1,a\ge0\), eventually
\[
 \Pr[\text{expanded proof of size at most } n^k]
 \le n^{-a} + \Pr[\text{a rank defect at some }2\le j\le k].
\]
Both events quantify over the allowed choices from the original reduction. The right-hand probability is still open. [gap_if_higher_rare](OrderTwo.lean) takes the missing estimate as an explicit hypothesis. At the specified sample count the unconditional size lower bound remains \(\Omega(n^4)\).

## Related results

The same four-coordinate test applies to a higher-order family of shifts with a common core if no other active shift interferes on the chosen coordinates. [star_active](Star.lean) and [star_rare](StarLaw.lean) formalize this case when linearly many small subsets cover the missing tests. At order two, a [different choice of mark size](pair-test.md) gives a complete set through any specified active pair. The seven-copy argument there handles dense coefficients as well.
