# A necessary rank defect for short polynomial-calculus proofs

**Result.** Fix a nonnegative integer \(k\). Under the [original sampling law](../README.md), outside an exceptional fraction eventually at most \(n^{-a}\) for each fixed natural \(a\), a successful proof of cost at most \(n^k\) forces a rank defect at some multiplier order \(1\le j\le k\). The matrix in the test uses shifted cubics and a family of surviving coordinate sets. Each active shift in the cancellation needs at least \(\lfloor n/4\rfloor-j\) other active shifts. The conclusions include \(m=\lfloor n^3/\log n\rfloor\).

Here success means deriving a nonzero polynomial of total degree at most two. We count monomial occurrences on multiplication lines only, with inputs, linear combinations and reuse free. The matrix event works simultaneously for every offset and every such proof. See [force_law and gap_force](Obstruction.lean) and [rank_reduction](RankReduction.lean).

**Update.** [First-order defects are rare](first-order.md). Keeping the budget at \(n^k\) and testing through order \(k+1\) also makes [order-two defects rare](pair-test.md). The remaining sufficient estimate in that test concerns orders \(3\) through \(k+1\). [The new reduction](LogSplit.lean) replaces order three by an event on all six-sets of the original matrix. The unconditional size bound at the specified sample count remains [quartic](Products.lean). A defect by itself gives no proof of the target.

## Retain all pairs

A single deletion of variables faces a [covering obstruction](../TernaryLWESampleGap.lean). Instead we test the same proof on a downward-closed family of coordinate sets. Let
\[
 s=k+3,\qquad R=\left\lfloor n/(768000\cdot 2^s s)\right\rfloor,\qquad B=2^s s R.
\]
For each monomial of a multiplication predecessor whose support has size at least \(s\), mark one \(s\)-subset of that support. Multiplication by a variable preserves the number of terms, so the resulting family \(H\) has at most \(n^k\) members. For fixed \(k\) and sufficiently large \(n\), \(n^k<R^{s-2}\).

Declare \(T\) live when, for every \(U\subseteq T\),
\[
 \#\{W\in H: U\subseteq W\}<R^{s-|U|}.
\]
Write \(L\) for the live family. All pairs and their subsets are live. No marked set is live. Each live \(T\) of size below \(s\) has at most \(B\) blocked extensions by one variable. Indeed the loads of the one-variable extensions of \(U\) sum to \(s\) times the load of \(U\). At most \(sR\) extensions can hit the next threshold. Sum this over the subsets of \(T\). [Pruning](Pruning.lean) checks the count and [ShortProof](ShortProof.lean) extracts the multiplication predecessors.

Choose a scale \(x\in(\mathbb F_q^\times)^n\). On face \(U\) evaluate at \(y_U\), equal to \(x\) on \(U\) and zero elsewhere. Define
\[
 \Delta_U f=\sum_{V\subseteq U}(-1)^{|V|} f(V).
\]
On a monomial this vanishes unless the support is exactly \(U\). Consequently \(\Delta_U\) vanishes on every predecessor at every live \(s\)-set. Some choice of the scale detects the target on a set of size at most two. [Faces](Faces.lean) proves both statements.

## Replay and the rank test

Let \(f_h\) be the original sample polynomials. Write \(W_d\) for the space of functions on live faces spanned by
\[
 U\longmapsto {\bf 1}_{T\subseteq U} f_h(y_U),\quad T\in L,\quad |T|<d .
\]
In Lean we allow arbitrary values on discarded faces. Their dimension cancels in consecutive differences. Let \(P_j\) read all \(\Delta_U\) with \(U\in L,\ |U|=j+3\). A shift from \(W_j\) vanishes under \(P_j\). Hence
\[
 \dim P_j(W_{j+1}) + \dim W_j \ \le\ \dim W_{j+1}.
\]
A **rank defect** means strict inequality. By rank-nullity this happens exactly when a combination of shifts of order \(j\) has zero top coefficients but cannot be represented on live faces using smaller shifts. See [defect_iff](RankTest.lean).

If equality holds at each order zero through \(k\), replay the proof in \(W_{k+1}\). The samples lie there and the field equations vanish. Before a multiplication the predecessor has zero top coefficients on live \(s\)-sets, so equality at \(k\) moves it to \(W_k\). Multiplication by \(X_i\) replaces \(T\) by \(T\cup\{i\}\) and scales by \(x_i\). A discarded shift stays zero on live faces. This restores \(W_{k+1}\). The final target has zero top coefficients at every order, so repeated descent puts it in \(W_0\), contrary to detection. [Tables](Tables.lean) and [Descent](Descent.lean) check this replay, including arbitrary reuse.

## What the cubic tensor adds

Write \(c_T\) for the vector of sample weights at a shift \(T\) of size \(j\). For three distinct fresh indices \(u,v,w\), that shift contributes
\[
 (-1)^{j+1} 6x_ux_vx_w \sum_h (c_T)_h A_{hu}A_{hv}A_{hw}
\]
to the top coefficient on \(T\cup\{u,v,w\}\). The [tensor distance event](DistanceLaw.lean) supplies at least \(M=\lceil\lfloor n/4\rfloor^3/1024\rceil\) nonzero triples whenever \(c_T\ne0\), even avoiding any prescribed set of fewer than \(\lfloor n/4\rfloor\) coordinates. The [missing-triple bound](Fresh.lean) discards at most \(3Bn^2<M\) triples at each live \(T\).

For every \(S\supseteq T\) of size below \(\lfloor n/4\rfloor\), a surviving nonzero triple outside \(S\) requires a different active shift \(V\) in its union with \(T\). Thus \(V\setminus T\) has one to three elements, all outside \(S\). This excludes order zero. Choosing one element of each such difference to form a hitting set proves the lower bound on the number of neighbors. Counting the triples a neighbor can cover also gives
\[
 M\le 3Bn^2+\sum_{V\in\mathcal N(T)}n^{3-|V\setminus T|},
 \qquad
 \mathcal N(T)=\{V\ne T:c_V\ne0,\ |V\setminus T|\le3\}.
\]
See [FaceTensor](FaceTensor.lean) and [Neighbours](Neighbours.lean).

## What remains to prove

The [reduction](RankReduction.lean) gives, for fixed \(k,a\) and all sufficiently large \(n\),
\[
 \Pr[\text{expanded proof of size at most }n^k]
 \le n^{-a}+\Pr[\text{some allowed }H,b,x,j\text{ give a rank defect}].
\]
The marks may depend on the sampled matrix and the entire proof. A bound for one predetermined family would not suffice. The kernel alone is also the wrong quantity. Commuting two input factors already produces cancellations that lift to identities among full products. We need to control the excess dimension after the smaller shifts are accounted for. The hypothesis in `gap_if_rank_rare` is explicit.

One way to see the limitation of the counting bound is to take all \(j\)-subsets active. For \(j\ge1\) every new triple supplies a possible neighbor by replacing one element of \(T\). This family has polynomial cardinality for fixed \(j\). Such incidence data say nothing about whether the same coefficients can cancel on all the triples. The missing argument must use the simultaneous coefficient equations or another constraint on actual proofs.
