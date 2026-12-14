# Terminal-preserving contraction and the scope of the square-root conjecture

The conditional conflict with a square-root lower bound for index calculus survives charging all preprocessing and requiring full-rank verified relations. The [fixed-shift audit](semaev-conditional-square-root-counterexample.md) establishes that recovery implication. This note checks the terminal and precision estimates on which its relation-separation premise depends, and gives a Boolean-counting formulation of the final residual step. The original Cauchy–Hermite recursion remains a premise of this comparison. [Liu–Zhang–Ren, Theorems 1.1 and 4.3 and §5](https://opencryptology.org/2026/3020.pdf#page=16).

## What survives when the boundary is left open

Fix an assignment of all open Boolean wires. Each host tensor is then a scalar tensor in the remaining ports. Appendix D's vertex labels, packet construction, interpolation coefficients and mode weights depend on the graph, chosen recursion parameters, and interpolation node. Any dependence on a boundary value occurs only in evaluating the retained original tensor. Thus the same construction applies to all assignments and routes each terminal to the group containing its host. The children have disjoint boundary sets and new packet vertices have zero boundary ports. This gives the pointwise form of Lemma 5.1 from the scalar algebraic identities. [OpenAI, Appendix D](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex). [Liu–Zhang–Ren, Lemma 5.1](https://opencryptology.org/2026/3020.pdf#page=18).

For the simultaneous grouping bound, let \(M\) be the number of internal edges, \(B\) the number of terminals, \(\Delta\) the maximum degree, and \(\tau\) the maximum number of terminals on a single vertex. Independent uniform labels give a total internal edge-pair load variance at most \(2M\Delta\). Pairs of edges sharing a vertex are the only possible contributors. For one label coordinate, the sum of variances of the 64 terminal loads is at most \(\sum_v d_v^2\le B\tau\), where \(d_v\) is the number of terminals on vertex \(v\). Weighting the terminal squared deviations by \(M\Delta/(B\tau)\) and fixing labels by conditional expectations bounds an individual terminal load by

\[
B/64+\sqrt{(a+2)B\tau}\le B/32+16(a+2)\tau .
\]

Packing gives at most \(3M/64\) real ports of either side per group; there are at most \(3M/32<M/8\) child edges. The sum of child edges is \(2M\) since both endpoints of every original edge are retained, each with a new edge to a packet vertex. In the paper's network, each terminal has a distinct equality host that always retains one internal edge. Even at an early stop, \(B\le 2M\) in the stopped subgraph. These incidence facts account for the low residual maximum degree. [Liu–Zhang–Ren, Lemmas 5.1 and 5.3](https://opencryptology.org/2026/3020.pdf#page=19).

## Precision and work estimates

In the taper estimate, let \(L=2^a\), \(i=v_2(t)\) for a nonzero active node, and \(D=L/2^i\). The consecutive interpolation nodes cover each residue modulo \(2L\) once. For \(j=1,\ldots,a-i\), exactly \(D/2^j\) nodes \(q\) have \(v_2(q)=i+j\) and the same number have \(v_2(t-q)=i+j\). In the first class \(v_2(t-q)=i\) and in the second \(v_2(q)=i\). All remaining nonzero differences in the Hermite-basis product have equal valuations in numerator and denominator. Thus for multiplicities \(h\max(0,u-i)\) the grouped contribution to the valuation is at least \(-hD\sum_{j=1}^{a-i}j^2/2^j\ge-6hD\). The finite sum is exactly \(6-(n^2+4n+6)/2^n\) for \(n=a-i\). [Lean check of the finite sum and taper inequality](SemaevHermiteTaper.lean). [OpenAI, Appendix D, Tapered Hermite recovery](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex).

Write \(b=\lceil\log_2 p\rceil\), \(S=\Theta(mb)\), \(\lambda=\lceil\log_2 S\rceil\), and \(m=\Theta((\log b)^{1/4})\). The complete core expansion has \(\sum M\le2^dS\) over its active calls of a fixed term at depth \(d\). With the taper schedule \(u_d=\Theta(\lambda/2^d)\), its logarithmic count of mode choices has the bound

\[
O\!\left(\sum_{d<d_*}\frac{2^dS}{\sqrt{\lambda/2^d}}\right)
=O\!\left(\frac{S}{\sqrt\lambda}2^{3d_*/2}\right)
=O(b/\lambda^{7/40}),\qquad d_*=\lceil\log_{32}(4m)\rceil .
\]

The additional node and interpolation choices contribute \(O(64^{d_*}\log S)=O(\lambda^{13/10})\) to the logarithm. A stopped entry is queried at fixed boundary values. The continuation multiplies the scalar outputs of the children one at a time, so its work is a sum over the children of each mode and is bounded by the maximum scalar recursion path, including the per-depth factor 64. Here the numerator of the mode log-count is \(S8^{-d}\) rather than the summed edge count for the distributed expansion. This gives \(O(S/\sqrt\lambda)\) in the exponent, including direct summation below the leaf threshold. At a depth-limited stop, the terminal recurrence gives \(B=O(b/m)\). At an early stop the host-incidence bound gives \(B=O(S/\sqrt\lambda)=O(b/m)\). The residual graph has \(\Theta(b)\) edges and maximum degree \(\Theta(b/m)\). The degree-sensitive logarithm is then \(\Theta(\log m)\), giving the final conditional exponent \(O(b/\sqrt{\log\log b})\). [Liu–Zhang–Ren, Lemmas 5.2–5.3](https://opencryptology.org/2026/3020.pdf#page=20).

## Unweighted counts suffice for the residual digit contractions

The final residual contraction can be stated using a narrower output interface. Suppose an engine counts satisfying assignments of Boolean tensor networks with the degree-sensitive bound of Lemma 5.2 for Boolean entries and the same local entry-evaluation cost. It then suffices for the residual arithmetic in §5.3. The reduction depends on availability of all the stopped core tensors from the previous step.

Fix an expanded term and a digit at each of its \(n\) vertices. Write the nonnegative digit entry at vertex \(v\), for port assignment \(\alpha_v\), as

\[
\sum_{e<\kappa,\ f<\ell} a_{v,e,f}(\alpha_v) U^e z^f,
\qquad 0\le a_{v,e,f}(\alpha_v)<2^h .
\]

To obtain one coefficient \([U^I z^J]\) of the contracted digit before reducing \(U\), give each vertex selector bits for \((e_v,f_v)\) and \(h\) private bits for \(u_v\in[0,2^h)\). The local acceptance test is

\[
e_v<\kappa,\qquad f_v<\ell,\qquad u_v<a_{v,e_v,f_v}(\alpha_v).
\]

A single further vertex accepts the selectors when \(\sum_v e_v=I\) and \(\sum_v f_v=J\). For any original wire assignment and selectors with these sums, exactly \(\prod_v a_{v,e_v,f_v}(\alpha_v)\) assignments of the private bits are accepted. Summing recovers the exact integer coefficient. Private bits can be joined to all-ones caps and all edges can be subdivided into a bipartite graph with equality vertices, preserving the count. The number of queried coefficients is at most \((n(\kappa-1)+1)\ell\). These counts reproduce the integer polynomial needed for the paper's digit and guard-precision reconstruction. [Lean check of the weighted-to-unweighted counting identity](SemaevDigitCounting.lean). [Liu–Zhang–Ren, proof of Theorem 4.3](https://opencryptology.org/2026/3020.pdf#page=22).

With the parameters of §5.3, the additional wire count is \(O(nh+n\log(\kappa\ell))=O(\beta)\), where \(\beta=\Theta(b)\), \(h=\lfloor\beta/(n+1)\rfloor\), and \(n=O(m^{6/5})\) with \(n\ge4m\). The augmented local degrees are \(O(\beta/m)\), including the global selector check with \(O(n\log(\kappa\ell))\) ports. The maximum query-entry cost remains a polynomial factor times \(2^{O(b/m)}\). Thus the stated residual rate is preserved under this reformulation. Boolean entries here can still be high-arity, with a supplied entry evaluator. A bound for fixed-width CNF only would need a further size-preserving compilation. The original pointwise core expansion still uses signed intermediates and precision-dependent cancellation.

## Comparison with the original sampling law

At balanced density \(N^r/(r!p)=\Theta(1)\) and \(N=r2^{r-1}\), Stirling's formula gives \(b=r(r-1)+O(r)\). A direct core using the preprint's arithmetic gadgets for \(r\) summands has size \(\Theta(rb)=\Theta(b^{3/2})\), although \(r\) address words of \(\log_2N\) bits still give \(\Theta(b)\) terminals. Plugging this core size into the on-demand scalar continuation estimate \(2^{O(S/\sqrt{\log S})}\) supplies no \(2^{o(b)}\) bound. At the early-stop threshold \(M=O(S/\sqrt{\log S})\), the estimate \(B\le2M\) gives no improvement over the original terminal count. A transfer to this specific input family would need a more compact arithmetic representation or sharper core estimates. The preprint's conditional conflict with the general work bound already follows from its structured factor bases.

An independent [decision-SAT transfer](semaev-wide-decision-transfer.md) derives the same conflict from a uniform bound for growing-width formulas. The [shifted-radix complexity implication](semaev-shifted-radix-factor-base.md#complexity-consequence-at-arity-three) shows that even a fixed arity of three retains a complexity-class barrier if arbitrary coordinate routines are admitted for relation discovery.
