# Lower bounds with challenge-dependent relation targets

Let \(E/\mathbb F_p\) be a smooth elliptic curve with \(E(\mathbb F_p)=\langle G\rangle\) of odd prime order \(q\). The challenge is \(H=[s]G\) for uniformly random \(s\in\mathbb F_q\). The object of the calculation is recovery of \(s\). The affine form below refers to arithmetic in \(\mathbb F_q\), and rational coordinate functions are over \(\mathbb F_p\). We keep these two fields separate. This note extends [fresh linear-algebra search](semaev-fresh-linear-search.md) in the target direction. All relation targets may now be deterministic functions of the same challenge, including \(H\) itself.

## Computation model

Fix the random tape, including the randomness used to choose factor bases. Before accessing \(H\), arbitrary preprocessing of the public curve and generator is allowed and charged to the work budget. The program can store arbitrary rational points from the public curve. Factor bases can be structured. On any fixed discrete path a group register is of the form \(R+[a]H\) for a fixed rational point \(R\) and a scalar \(a\in\mathbb F_q\). Addition, negation, and multiplication by any scalar fixed on the path preserve this property. The algorithm may also apply a fixed rational map from \(E\) to \(E\) to a register, with the map evaluated at its extension to the smooth projective curve. Such a map extends by properness and is a translation followed by a homomorphism, allowing the zero homomorphism. The homomorphism on the cyclic rational group is multiplication by a scalar modulo \(q\). Hence these point-generation operations preserve affine registers even if their geometric degrees are large. See [Silverman, Chapter III, Theorem 4.8](https://doi.org/10.1007/978-0-387-09494-6).

Decisions may freely use equality of point registers, including exact lookup in a prepared table keyed by a full point. Count every available register and stored point in the work bound. Other decisions use the explicit coordinates through the following operations:

- On a fixed discrete path, a probe chooses one nonconstant affine register \(U=R+[a]H\) as its parameter. It may read rational functions of \(U\), compare them for equality, take ranks and read pivots and ratios of minors of augmented matrices, or extract candidates from an announced list of field values. Every function used in a probe is fixed on that discrete path. Numerical values from earlier probes may be retained and reused in later ones whenever all functions tested in that later probe have the stated representation in its chosen parameter.
- For a matrix probe, a common effective polar divisor on \(E\) of degree at most \(\delta\) bounds all its entries, including auxiliary columns. Inspecting a coefficient from linear elimination uses a ratio of minors of size at most the matrix dimension. A single rank query uses a nonzero minor of maximal generic size. Count each inspected scalar, rank decision, and list query. With work \(W\) there are at most \(W\) such decisions, each matrix has dimension at most \(W\), and each list has length at most \(L\). The scalar version fits by taking a matrix of dimension one. Constant registers and functions produce fixed answers. Choices can depend on previous decisions, so the scalar coefficients of a new target and its coordinate method can both be adaptive.
- A factor point can be selected from a structured list by the discrete outcomes, or obtained from the permitted group and rational-map operations. A rational-function coordinate can be compared to listed grid coordinates to select a factor. Exact relation verification between affine registers is a group equality. Recovery using linear algebra on the resulting relation coefficient vectors and chosen blinding scalars has a fixed scalar answer on each discrete path. We also allow one final scalar readout through a rational function of the selected affine parameter, as analyzed separately below.

The parameter \(U\) may change between probes. A probe that uses data from several registers fits when those data, taken together, admit the low-degree description in its chosen parameter. No global bound on the degrees of the maps \(H\mapsto U\) is imposed. Nonlinear coordinate processing that branches on large subsets of the field or cannot supply a low-degree test belongs to a different model.

## End-to-end bound with one affine parameter per probe

**Theorem.** Under this model the probability of recovering \(s\) in work \(W\), with a discrete-path scalar output, is

\[
 O\left(\frac{(1+L\delta)W^2}{q}\right).
\]

Thus when \(L\delta=q^{o(1)}\), constant success probability requires \(q^{1/2-o(1)}\) work. The same threshold holds for expected work by truncation. No independence or freshness of chosen targets is required.

**Proof.** Fix the random tape as above and follow the default path obtained by treating affine handles as formal labels for affine functions of \(s\) over \(\mathbb F_q\). Two such functions are either identical, different constants after subtracting their slopes, or equal at exactly one \(s\). Default group comparisons return equality precisely in the identical case. The first deviation from the path due to a group equality or a table hit lies in the collision sets of the at most \(O(W)\) registers created on that path. Their union has size \(O(W^2)\).

For each coordinate probe on this same path, take default answers as rational identities in that probe's own parameter \(U\). These defaults remain well defined even when successive probes use unrelated coefficients \(a\). A pole or zero of a nonzero rational function of polar degree \(d\) can occur at at most \(2d\) rational points in total. For rank, choose any one generically nonzero minor of maximal rank, and include the shared polar support. For pivots and scalar comparisons, clear the finitely many denominators in a ratio or a bounded combination of ratios. A minor of size \(j\) has poles bounded by \(j\Delta\) when the entries lie in \(L(\Delta)\). Hence the exceptional set for a single matrix decision has size \(O(\delta W)\). A list query uses at most \(L\) such tests. Include poles of all expressions used in a comparison, also when the comparison is a rational identity. For a nonconstant affine handle, \(s\mapsto R+[as]G\) is a bijection from the scalar space to \(E(\mathbb F_p)\). The same cardinal bound therefore applies to the exceptional *secrets*, regardless of the integer size of \(a\).

An actual run follows the default path until its first different answer. In particular it uses exactly the group forms, matrices, lookups, and coordinate tests on that path before any such departure. Take the union of the exceptions from the at most \(W\) coordinate decisions and the group collisions. Its size is \(O((1+L\delta)W^2)\). Off that union the output scalar depends only on the fixed path and can be correct at one secret at most. Averaging over the random tape proves the result. This proof includes relations which are always valid among generated group handles. Their coefficient in \(s\) must cancel, so they cannot make the final discrete-path scalar vary.

For a direct Semaev matrix in one target register, \(\delta\le 2^r\) since the target abscissa has pole order two on \(E\). For a sparse ternary chain, the corresponding fresh input bound is constant. These estimates apply on a fixed path after specifying the grid, restrictions, and other target-independent coefficients. They permit arbitrary fixed factor bases of size \(q^{o(1)}\) and arbitrary sequences of affine targets, as well as a wider class of reused matrices if their functions have the required common poles in the newly chosen parameter. They do not prove this pole bound for unrestricted row reuse.

### Explicit factor bases of arbitrary size

A stronger charge for coefficient inspection removes the small-factor-base restriction. For probe \(j\), let \(s_j\ge1\) bound the size of its matrices, let \(\delta_j\) bound its common pole divisor, and let \(L_j\ge1\) be the number of scalar tests made by that probe, including every candidate label in a grid-root query. The same proof gives the exact resource dependence

\[
 \Pr[\text{success}]\ \ll\
 \frac{1+W^2+\sum_j L_j\delta_j s_j}{q}
\]

when the sum is uniformly bounded on the default paths. If each probe costs at least its presentation size \(s_j\), then \(\sum_j s_j\le W\). If candidate labels for a single list query come from an explicitly stored factor base, charge the storage or creation of each label once. This gives \(L_j\le W\) regardless of the structure, size, or earlier adaptive choice of the base. Hence the success bound is \(O((1+\delta)W^2/q)\) for \(\max_j\delta_j\le\delta\). It reaches the square-root exponent even at fixed summation arity and with factor-base sizes that are powers of \(q\). In particular no condition \(\log q\sim r\log N\) is needed here. Checking an implicitly represented membership list and repeatedly reading an old large matrix with only constant charge need separate treatment.

## A rational field output can be allowed

The discrete-path output assumption can be relaxed without giving the final field element an unproved randomness property. Suppose the output on the default path is a rational expression \(f(U)\), where \(U=R+[as]G\) with \(a\ne0\) and \(f\) has pole degree \(d<q\). Interpret its value by taking the integer representative in \([0,p-1]\) and reducing it modulo \(q\). A constant \(f\) is correct at most once. For nonconstant \(f\), let \(S\) be the set of secrets for which this readout is defined and correct. Then

\[
 |S|(|S|-1)\ \le\ 2d(q-1)\bigl(1+\lfloor 2(p-1)/q\rfloor\bigr).
\]

Indeed, for two successes \(s,s+h\) with \(h\ne0\), the difference of the integer output representatives lies in \([-(p-1),p-1]\) and is congruent to \(h\) modulo \(q\). This allows at most \(1+\lfloor 2(p-1)/q\rfloor\) constants \(c\). Each such pair yields

\[
 f(U+[ah]G)-f(U)=c\bmod p.
\]

For fixed \(h,c\), this equation is not a rational identity. An identity would make the pole divisor of \(f\) invariant under translation by \([ah]G\). A nonempty invariant pole support has at least \(q\) points because every nonidentity translation in the prime-order rational group acts freely with orbits of length \(q\). This contradicts \(d<q\). The displayed equation is thus a nonzero rational equation with pole degree at most \(2d\), so has at most \(2d\) solutions in \(U\). Count ordered pairs by \(h\) to get the estimate. Hasse's bound makes the factor in parentheses bounded when \(q\to\infty\).

This adds \(O(\sqrt{d/q}+1/q)\) to the end-to-end probability bound. For example, a final output with degree \(O(\delta W)\) at sub-square-root work adds \(o(1)\). The proof neither compares the integer representations of field values during search nor assumes that reducing one modulo the other is a field homomorphism.

## Why one affine parameter is a restriction

Two target registers may be \(A=R+[a]H\) and \(B=S+[b]H\). Rewriting data from both in the parameter \(A\) uses the isogeny \([b/a]\), whose degree can be large. Applying a one-dimensional pole bound after that rewrite may overcount dramatically. The [batched-target analysis](semaev-adaptive-target-batches.md) treats certain mixed probes directly on products of elliptic curves. A different obstruction comes from sparse row feedback: even with a single target, repeated scalar extraction and rescaling can destroy the pole bound, as in the [dynamic row analysis](semaev-dynamic-row-provenance.md).

### Unrestricted scalar feedback has balanced rank tests

The target-degree obstruction persists if one simplifies identities on the rational inputs first. Write \(E:y^2=f(x)\) in short Weierstrass form with \(p>3\), and let \(t=x(H)\) for \(H\ne O\). The actual last ternary source \(F_r=S_3(U,X,t)\) has \([U^2X^2]F_r=1\) and \([UX^2]F_r=-2t\). Start with \(tF_r\) using an extracted coefficient. Given \(t^aF_r\), rescaling by its own \(U^2X^2\) coefficient squares the scalar. Rescaling by \(t\) adds one to the exponent. Binary exponentiation takes \(O(\log p)\) scalar row operations to form

\[
\left(t^{(p-1)/2}-1\right)F_r.
\]

All rows have degree at most four in the solved variables, and its singleton rank is zero exactly when \(t\) is a nonzero square. This rank decision has two macroscopic branches on the actual distribution. For the quadratic character \(\chi\) with \(\chi(0)=0\), the difference between the counts of \(H\) with square and nonsquare nonzero abscissa is

\[
\sum_{x\in\mathbb F_p}\chi(x)(1+\chi(f(x)))
=\sum_{x\in\mathbb F_p}\chi(xf(x)).
\]

The cubic has no rational root, since the rational group has odd order and a rational root gives a rational point of order two. Thus \(xf(x)\) is a squarefree quartic. The smooth projective double cover \(v^2=xf(x)\) has genus one and two rational points at infinity from its monic even-degree leading term. Hasse's bound gives \(O(\sqrt p)\) for the final sum. There are at most two points with zero abscissa. Consequently either answer occurs at \(q/2+O(\sqrt p)\) points, independent of which one is declared the default. This is a barrier to extending the rare-deviation proof to arbitrary scalar-dependent feedback. It does not show that the rank test finds any useful relation or that a canonical Gröbner-basis implementation performs such rescalings.

### A limited number of unrestricted answers

The transcript bound can accommodate such tests in small numbers. Allow additional black-box decisions depending arbitrarily on the concrete coordinates and on all saved values. These decisions may affect control only through discrete answers. Assume their complete answer strings have at most \(M\) possibilities, and require the remaining instructions to satisfy the original model once a string is prescribed. For example, at most \(k\) additional binary answers give \(M\le2^k\) after padding to fixed length. If the original theorem bounds success by \(P(W)\), the new bound is \(\min(1,MP(W))\).

For each fixed answer string, replace the black-box decisions by that string, retaining their declared charges, and run the original default-path proof. A successful real run with that string is also successful in its replacement execution. A union bound over the strings proves the claim without any distributional assumption on their answers. This applies to both the one-parameter and mixed-probe bounds. In particular \(k=o(\log q)\) leaves the square-root exponent unchanged. A procedure that takes an unrestricted numerical field value as a branch choice may already spend \(\asymp\log q\) bits in one instruction, so this extension does not cover arbitrary coordinate-dependent computation.

The [Lean companion](IndexCalculusTranscript.lean) checks the finite affine pullback, transcript union bound, and pair-incidence inequality used by the rational-output and mixed-probe arguments. The divisor degree bounds are written proofs.
