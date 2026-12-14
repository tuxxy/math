# Pair coefficients and the remaining rank estimate

## Result

Let \(q=n^{\kappa+o(1)}\) be prime with fixed \(\kappa>0\). Sample \(A\) uniformly from \(\mathbb F_q^{m\times n}\), where \(m/n\to\infty\) and \(m=o(n^3)\). Fix integers \(k\ge1\) and \(a\ge0\). We keep the original sampling law. The extra order below changes only the test applied to a proof.

* With at most \(n^k\) marks of size \(k+3\), [first_rare](FirstRank.lean) bounds the probability of any order-one rank defect by \(n^{-a}\) for all sufficiently large \(n\).
* With at most \(n^k\) marks of size **\(k+4\)**, [padded_rare](PairResult.lean) gives the same bound at order two. This includes all sparse and dense pair coefficients. Order one in this test follows by applying the first statement with \(k+1\).

In both statements we take the union over marks, offsets and nonzero coordinate scales *inside* the probability. The marks may depend on the sampled matrix and the entire proof. [gap_pair_rare](PairResult.lean) specializes the second result to \(m=\lfloor n^3/\log n\rfloor\).

At this sample count, write \(P_k\) for the event that some right-hand side admits a polynomial-calculus proof of a nonzero polynomial of degree at most two with at most \(n^k\) monomial occurrences on variable multiplication lines. Inputs and linear combinations are free. [gap_third](PairResult.lean) proves
\[
  \Pr(P_k) \le n^{-a}+
  \Pr(\text{a rank defect at some }3\le j\le k+1
        \text{ with at most }n^k\text{ marks of size }k+4).
\]
The right-hand event is still open. [gap_homogeneous](Homology.lean) gives a sufficient estimate involving only the leading cubics and the marks. We describe it below.

## Keeping a chosen pair

Write \(p\) for the maximum multiplier order tested and \(s=p+3\). Use the [same pruning rule](rank-reduction.md) with \(R=\lfloor n/(768000\cdot 2^s s)\rfloor\). A proof costing at most \(n^k\) supplies at most \(n^k\) marks for **any** \(p\ge k\). We take \(p=k+1\). This raises the largest potential defect order by one.

More generally, suppose \(k+j\le p+1\) and fix a live \(j\)-set \(T\). Call a subset heavy if at least \(R^{k-1}\) marks contain it. At most \(2^s n^k/R^{k-1}=O_{k,p}(n)\) subsets are heavy. Any discarded face of size at most \(j+3\) contains a heavy subset, because \(s-(j+3)\ge k-1\).

Discard the coordinates of \(T\) and all blocked single extensions of \(T\) from the candidate pool. At most \(j+n/768000\) coordinates are lost. For each heavy \(W\) with \(|W\setminus T|\ge2\), forbid one pair in \(W\setminus T\). A graph with \(O_{k,p}(n)\) edges on the remaining pool has an independent set \(S\) of size at least \(c_{k,p}n\). Every face of size at most \(j+3\) in \(T\cup S\) is live. A failed load inequality with at most one coordinate outside \(T\) would contradict the starting choice of \(T\) or the removal of its blocked extensions. Any other failed inequality would have put a forbidden pair inside \(S\). See [complete_through](Complete.lean).

At \(j=2\), this lets us hold a specified active pair \(T=\{a,b\}\) fixed. The [block obstruction](OrderTwo.lean) concerns \(p=k\), where the heavy-set estimate at order two can be quadratic. That obstruction still applies to that test.

## The five-coordinate test

For the order-two table \(c\), set \(u_{ij}=c_{\{i,j\}}/(x_i x_j)\) for distinct coordinates. At each live five-set \(I\) we obtain
\[
  \sum_{\{i,j\}\subset I}\sum_h u_{ij}(h)
       \prod_{v\in I\setminus\{i,j\}} A_{hv}=0.
\]
There are ten unordered pairs. The common factor removed is \(-6\prod_{v\in I}x_v\). [quint_cancel](QuintCancel.lean) checks this equation. Call the test injective if it forces every off-diagonal coefficient to vanish. We first construct a matrix with this property.

### Seven copies

Use the [degree-five specialization](../TernaryLWEDense.lean) in \(w=O_\kappa(m^{1/3})\) variables. For its linear forms \(L_h\), the ordinary relation \(\sum_h Q_h L_h^3=0\) with homogeneous quadratic \(Q_h\) forces every \(Q_h=0\). In the parent theorem the lower filtration piece is affine linear at this order, and the pair and field terms vanish for sufficiently large \(q\). Two differences recover the symmetric quadratic coefficients. The statement extends to the packing field by applying basis coordinate maps.

Take seven identical copies of the matrix. Choose two copies of the same coordinate, and subtract the five-coordinate equations obtained by using one or the other alongside four positions from the remaining five copies. Terms whose pair avoids the changed position cancel. The surviving equations are exactly the [four-coordinate test](first-order.md) on the differences of pair coefficients. The five-copy witness forces all those differences to vanish. Consequently a cross-copy coefficient depends only on the two underlying coordinates. These coefficients form a symmetric array, including entries for two copies of the same coordinate.

Take one position from each of five different copies. The underlying coordinate labels can repeat freely. Contract all five slots against the same vector \(y\). This gives ten times the ordinary quadratic relation with \(Q_h(y)=\sum_{i,j}u_{ij}(h)y_i y_j\). As \(10\) is invertible, all cross-copy coefficients vanish. For a pair lying in a single copy, take three further positions in three distinct other copies. Only this pair contributes. Injectivity for the unshifted cubes forces its coefficient to vanish too. See [FiveSlots](FiveSlots.lean), [SevenCopies](SevenCopies.lean), [PairContract](PairContract.lean) and [seven_witness](OrdinaryTwo.lean).

### Sampling and the two unpacked endpoints

The test matrix has at most \(t^2m\) columns for \(t=7w\). Add the symmetry and zero-diagonal constraints as constant rows. [pair_replace_count](PairGuard.lean) gives failure probability at most \(3t^2m/Q\le n^{-4}\) when replacing one column of a good matrix uniformly over an extension of size \(Q=q^{b_0}\ge n^{10}\). The degree \(b_0\) is fixed. For any fixed \(S\) of linear size, combine disjoint groups of \(b_0\) of its columns by the weights of a field basis. This is a bijective way of packing the original random entries. There are \(N=\Theta_{k,\kappa}(n)\) independent uniform packed columns. The [maximal partial replacement estimate](Amplify.lean) gives probability at most
\[
  N^t 2^t t\,n^{-4(N-t)} \le n^{-N}
\]
of no injective selection. Here \(t=o(n)\). Union bounding over at most \(2^n\) possible sets \(S\) pays even for choices made after seeing \(A\). See [PairRate](PairRate.lean).

Keep \(a,b\) **outside** all groups. The five-slot equations persist by multilinearity on disjoint supports. The packed selection forces all its internal pair coefficients to vanish. The same selection is injective at order one, since multiplying a four-slot relation by a new linear multiplier gives a five-slot relation. Use one external endpoint at a time with four packed positions. Order-one injectivity kills all mixed coefficients. Finally both endpoints with three packed positions give the unshifted cubic test on the original \(u_{ab}\), forcing \(u_{ab}=0\). No invertibility of a packing map on *pairs* is needed. [PairPack](PairPack.lean) and [PairSample](PairSample.lean) verify the argument.

## The original, unpadded test

We have a separate restriction for \(p=k\ge2\). For any fixed \(C\), except with probability eventually at most \(n^{-a}\), a defect with at most \(n^2/10^8\) active pairs requires a coordinate in more than \(C n^{k-1}\) marks. That coordinate has at least \(n/10^6\) active neighbors. The [precise statement](PairLaw.lean) additionally bounds from below the number of four-sets giving high load at that coordinate.

Indeed the [weighted count](PairWeight.lean) implies that vertices of degree at least \(n/10^6\) cover every edge of such a sparse graph. There are at most \(n/16\) of them. The [spread property](PairCover.lean) supplies a center with at least \(n/8\) neighbors outside the cover. No two outside vertices support an active pair. With the center fixed, the five-coordinate equation becomes the four-coordinate test on those neighbors. [PointedHoles](PointedHoles.lean) shows that a bound of \(C n^{k-1}\) on incident marks would let us cover all missing tests by linearly many small subsets, contradicting [star_rare](StarLaw.lean). The latter estimate also applies at higher orders when all participating shifts share a fixed core and the missing tests have such a cover.

## Why order three is different

Use variables \(Y_i\) for coordinate indicators. Products satisfy \(Y_i^2=Y_i\) on faces, so their highest-degree multiplication satisfies \(Y_i^2=0\). Discard monomials with nonlive support. With unit scales the leading cubic for sample \(h\) is
\[
  g_h=6\sum_{i<j<\ell}A_{hi}A_{hj}A_{h\ell}Y_iY_jY_\ell
\]
on the live triples. Let \(D_j\) take a tuple of degree-\(j\) multipliers to the degree-\((j+3)\) component of their sum against these cubics. For \(j\ge3\), the kernel already contains
\[
  Y_W(g_i e_l-g_l e_i),\qquad |W|=j-3,
\]
where \(e_i\) indexes the input and \(Y_W=\prod_{v\in W}Y_v\). Write \(B_j\) for their span. At order three \(W\) is empty. These cancellations can always be replayed.

[TopScale](TopScale.lean) checks that the leading map with arbitrary offsets and scales is obtained by diagonal changes of basis using \(\prod_{i\in T}x_i\) on each face. [Lift](Lift.lean) expands the shifted *full* input products on faces by inclusion-exclusion. Their difference vanishes since multiplication commutes. Removing its highest multiplier layer therefore expresses that layer by smaller shifts, even after restriction to the live family. [beyond_pairs](Homology.lean) concludes that an actual defect requires a vector in \(\ker D_j\setminus B_j\).

The remaining sufficient estimate is that the probability of **any** such vector over all admissible marks and \(3\le j\le k+1\) is negligible. This test has no right-hand sides or coordinate scales. A vector outside the commutation span could still replay for other reasons. [gap_if_exact](Homology.lean) is explicitly conditional. The unconditional bound at the specified sample count remains \(\Omega(n^4)\) expanded terms on multiplication lines.

## The first remaining order, as ten pairings

At \(j=3\), write \(a_T(h)=6\prod_{v\in T}A_{hv}\) on live triples, and take \(a_T=0\) elsewhere. For a table \(c\) supported on live triples define
\[
  Z(T,U)=\langle c_T,a_U\rangle+\langle c_U,a_T\rangle .
\]
On a live six-set \(W\) the leading equation is
\[
  \sum_{\{T,U\}:\,T\sqcup U=W,\ |T|=|U|=3} Z(T,U)=0 .
\]
The sum runs over the ten unordered partitions.

The map \(v\mapsto(\langle v,a_T\rangle)_T\) is injective on the tensor distance event, by the surviving triple estimate. If every \(Z(T,U)\) vanishes, put \(G\) equal to a left inverse of this map. Applying \(G\) in the second slot shows \(c_T=K a_T\) with \(K_{i j}=-G((c_U(j))_U)_i\). Applying the left inverse again gives \(K_{ij}=-K_{ji}\). Thus the table is a sum of the commutations. [Third](Third.lean) checks this argument and proves that a cancellation outside the commutation space must have at least one nonzero pairing.

There is a useful refinement. Call a pair tested if its triples are disjoint and their union is live. Fix any live triples \(T,U\), even overlapping ones. Suppose we have two families \(I,J\) of live triples whose respective rows \(a_X\) span the sample space. Require all pairs from \(T\) to \(I\), from \(J\) to \(U\) and from \(J\) to \(I\) to be tested. If every tested pairing vanishes, applying a left inverse on \(I\) expresses \(c_V=K a_V\) for \(V=T\) and all \(V\in J\) with the same \(K\). Consequently \(Z(V,U)=\langle a_V,K^\mathsf{T}a_U+c_U\rangle\) for these \(V\). The rows on \(J\) span, so vanishing on \(J\) forces vanishing at \(T\). [cross_transfer and tested_witness](TripleBridge.lean) check this implication with the two families as a hypothesis.

## A necessary order-three event on the original matrix

For \(m=\lfloor n^3/\log n\rfloor\), [gap_log_split](LogSplit.lean) gives, for fixed \(k\ge2\), \(a\ge0\), and all sufficiently large \(n\),
\[
 \Pr(P_k) \le n^{-a}+
   \Pr\bigl(\mathrm{LogSplit}(C_k,A)\ \lor\ \mathrm{FourthUp}(k,A)\bigr).
\]
Here \(C_k=\mathrm{sixCost}(k,k+1)\) is a constant. The second event asks for a leading cancellation outside the commutation space at an order \(4\le j\le k+1\) for the same allowed marks. The first event uses the **whole matrix**, with no choice of marks, offsets, or scales in its definition.

Take an arbitrary table \(c_T\in\mathbb F_q^m\) supported on triples. On each six-set \(W\) evaluate all ten pairings \(Z\) above. Let \(E\) consist of the six-sets on which some pairing is nonzero. Let \(B\) consist of those where the sum of the ten pairings is nonzero, and put \(S=E\setminus B\). The event \(\mathrm{LogSplit}\) requires such a table with
\[
 |B|\le C_k n^2,\qquad
 n^3\lfloor\log n\rfloor\le (4096000\cdot655360000)|S|.
\]
[The formal sum](SixReduction.lean) uses both orientations of every partition, which doubles the sum. This preserves vanishing in odd characteristic. [SixEquation](SixEquation.lean) identifies that sum with twice the top coefficient and shows that each \(W\in S\) has at least two **different unordered** partitions with nonzero pairing.

### Starting count and removal of the marks

All triples are live for sufficiently large \(n\) with \(p=k+1\). The number of discarded six-sets is at most \(C_kn^2\). Indeed, a load violation on a subset of size \(v\le6\) costs at least \(R^{k+4-v}\) marks, and it affects at most \(n^{6-v}\) six-sets. The sum of loads is \(2^{k+4}|H|\). [SixCount](SixCount.lean) bounds the count uniformly, even when the proof selected the marks after seeing the input.

Take disjoint blocks of \(\lfloor n/2\rfloor\) coordinates each. [HalfBlocks](HalfBlocks.lean) applies the tensor distance estimate under the original sampling law to each block. Except on a negligible event, in each block every nonzero sample combination has at least
\[
 M=\left\lceil \lfloor n/8\rfloor^3/1024\right\rceil
\]
nonzero triple responses, even avoiding any prescribed three coordinates for \(n\ge32\).

To transfer vanishing to a specified pair \(T,U\), take triples in the first block avoiding \(T\), and in the second avoiding \(U\). Delete all triples contained in a discarded six-set. If the number of discarded six-sets times \(64\) is less than \(M\), both families still span, and all required cross pairs are tested. [RobustBridge](RobustBridge.lean) proves this claim. Now also discard every live six-set with at least one nonzero pairing. If the same count condition held, cross transfer would force every pairing to vanish. Thus an extra cancellation has at least \(n^3/131072000\) live six-sets with nonzero pairings for large \(n\). [TripleSpread](TripleSpread.lean) proves this estimate. [SixReduction](SixReduction.lean) forgets the marks. All of these live six-sets lie in \(S\), and \(B\) can contain only discarded sets.

### The logarithmic gain

Write \(d(T)=|\{W\in E:T\subset W\}|\) for a triple \(T\), and \(H_v=\{T:d(T)\ge v\}\). Then \(v|H_v|\le64|E|\). We claim
\[
  t u\le64|E|
  \quad\text{if}\quad 2u\le M,\quad mt\le u,\quad |B|+tn^2\le u,\quad S\ne\varnothing.
\]
Assume the contrary. Then \(|H_t|<u\) and \(|H_u|<t\).

1. If \(T,U\notin H_u\), consider first-block triples avoiding \(T\). Exclude \(H_t\) and all complements of \(T\) in members of \(E\). Fewer than \(2u\) triples are lost. The remaining triples span, and [ThinDetects](ThinDetects.lean) selects a spanning family \(I\) of at most \(m\) triples. Each pairs to zero with \(T\) and has incidence less than \(t\).
2. In the second block avoid \(U\). Exclude its complements and all complements of the triples in \(I\) in members of \(E\). Fewer than \(u+mt\le M\) triples are lost. The remainder spans. All cross pairings vanish, so the rectangle argument gives \(Z(T,U)=0\). Thus every nonzero pairing touches \(H_u\). See [Incident](Incident.lean).
3. Since \(S\) is nonempty, some \(T\) belongs to \(H_u\). Each \(W\in S\) containing \(T\) has two different nonzero splits, so it contains another triple of \(H_u\). Two distinct triples can occur together in at most \(n^2\) six-sets. Consequently \(u\le d(T)\le |B|+|H_u|n^2<|B|+tn^2\le u\), a contradiction. See [Shared](Shared.lean) and [RankSpread](RankSpread.lean).

Take \(u=\lfloor M/2\rfloor\) and \(t=\lfloor\log n/4096000\rfloor\). The three numerical inequalities hold for sufficiently large \(n\), and the starting count gives \(|B|\le|S|\). Hence \(|S|=\Omega(n^3\log n)\). [LogSplit](LogSplit.lean) checks the constants and combines the probability estimates.

This counts simultaneous cancellations in a necessary witness. It gives no direct count of proof monomials. The pairings on different six-sets depend on the same table and the same sampled matrix. We still need to bound the probability that a single table meets the two requirements, and to control the higher orders.
