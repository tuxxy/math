# Extensions to the ternary-error LWE bounds

## Bounded errors and explicit secret constraints

[The bounded-error theorem](bounded-errors.md) covers error alphabets and secret-coordinate alphabets containing $\{-1,0,1\}$, including explicit ternary secret equations. It uses the parent sampling law. [wide_asymptotic](WideBounds.lean#L49) proves the growing degree and unrestricted proof-size lower bounds. [wide_no_polynomial_size](WideBounds.lean#L80) excludes polynomial-size proofs for $m/n\to\infty$ and $m=o(n^3/\log^9 n)$. Size counts all expanded lines, including any input used in a proof.

[bounded_errors](WideIntervals.lean#L65) also proves uniqueness and existence of the hard targets for bounded integer errors, including growing radii under a stated sufficient condition. [five_error_example](WideExample.lean#L119) proves the stretched-exponential bound with five errors and explicit ternary secret equations at exactly $m=\lceil n\log n\rceil$. The eleven Wide modules import only the parent companion, Mathlib and one another. The work on the logarithmic gap below concerns the original ternary system.

## Polynomial size in the logarithmic gap

Work in the direct encoding and sampling law of the [companion](../README.md). In particular $q=n^{\kappa+o(1)}$ is prime for fixed $\kappa>0$, $m/n\to\infty$, $m=o(n^3)$, and $A$ is uniform. All the bounds here concern derivations of a nonzero polynomial of degree at most two, simultaneously for all offsets. In particular they apply to a secret-coordinate equation or a refutation when these exist.

## What is checked

* [gap_quartic](Gap.lean) specializes the new $\Omega_\kappa(n^4)$ size lower bound to $m=\lfloor n^3/\log n\rfloor$. [asymptotic_quartic](Quartic.lean) covers the entire sampling regime. The exceptional fraction is eventually at most $n^{-a}$ for each fixed natural $a$. This estimate counts the monomials in the inputs actually written into a proof.
* [multiplication_lower and gap_products](Products.lean) prove the stronger bound with **free input and linear-combination lines**. Except on a fraction eventually at most $n^{-a}$ for each fixed natural $a$, every successful derivation has at least $n^4/640000$ monomial occurrences on its variable multiplication lines alone. [Paid](Multiplication.lean) gives the rules, [CheapProducts](Gap.lean) the exceptional event and [product_floor](Products.lean) the conclusion on each good matrix. Earlier lines have unlimited fan-out. A monomial in two product lines counts twice. This is a lower bound on expanded terms. The number of multiplication instructions is a separate measure.
* [The rank reduction](rank-reduction.md) shows that a proof using at most $n^k$ monomials on multiplication lines forces a cancellation at some order $1\le j\le k$ that cannot be represented using smaller shifts. Each active shift requires at least $\lfloor n/4\rfloor-j$ other shifts. [gap_force](Obstruction.lean) checks this implication under the original sampling law. [gap_if_rank_rare](RankReduction.lean) makes the missing probability bound an explicit hypothesis.
* [First-order rarity](first-order.md) holds simultaneously over all allowed marks, offsets and nonzero scales. [gap_first_rare](FirstRank.lean) checks the bound at the specified sample count. [order_two_barrier](OrderTwo.lean) shows why the same complete-subset argument fails at order two with the same mark size.
* [The pair test](pair-test.md) keeps the proof budget at $n^k$ and increases the mark size to $k+4$. [gap_pair_rare](PairResult.lean) excludes every order-two defect in this test with failure probability eventually at most $n^{-a}$ for each fixed $a$. [gap_third](PairResult.lean) reduces the short-proof event to defects at orders $3$ through $k+1$, up to that exceptional probability.
* [gap_homogeneous](Homology.lean) removes all offsets and scales from a sufficient test at the remaining orders. It also removes all cancellations coming from commutation of two shifted input factors. The rarity estimate for other leading cancellations is open.
* [The order-three reduction](pair-test.md#a-necessary-order-three-event-on-the-original-matrix) now uses the original matrix without any choice of marks. [gap_log_split](LogSplit.lean) reduces a short proof, outside a negligible event, to either a leading cancellation beyond commutations at orders $4$ through $k+1$, or a triple table whose pairings sum to zero on all but $O_k(n^2)$ six-sets and cancel nontrivially on $\Omega(n^3\log n)$ six-sets. The latter count measures a necessary witness. It does not increase the proof-size bound.
* Neither quartic bound establishes superpolynomial size. The earlier stretched-exponential estimate is much stronger in the smaller-sample regime. At the specific sample count here the earlier size estimate has exponent only of order $(\log n)^{1/9}$.

All new declarations are in the namespace `TernaryLWE.Extension`. The default Lake build includes the bounded-error modules. The other files study the logarithmic gap and are checked separately below.

## Necessary inputs

Take any subset of rows on which the response map is onto. For each point $x$, a linear right inverse gives an affine map from error space to secret space that passes through $x$. It sends the ternary grid into solutions of the subsystem. A polynomial of degree at most two vanishing on those solutions pulls back to a polynomial of degree at most two vanishing on the grid, hence to zero. Since $x$ was arbitrary, the polynomial was zero. This argument makes no restriction on the derivation.

For $r,t$ fixed, the probability of some $r$-row by $t$-column submatrix failing to have full row rank is at most
$$
  \binom mr\binom nt q^{r-t}.
$$
Indeed, a fixed nonzero row combination gives $t$ independent uniform outputs. Take $t=\lfloor n/2\rfloor$, $H>8/\kappa$ an integer and $r=\lfloor n/(8(H+1))\rfloor$. Except on a negligible event every successful script needs more than $r$ distinct sample inputs. Each sampled row has more than $n-t$ nonzero entries. The mixed third difference in three such coordinates is six times the product of those entries, independently of the offset. Thus each displayed sample costs at least $\binom{n-t}{3}$ monomials.

## Charging only multiplication lines

Fix a point $x$ at which the target is nonzero. While reading the proof, maintain a set $S$ of variables fixed to their values at $x$. On that slice every previous row must agree as a function with a linear combination of the original sample cubics. This holds for the inputs, since field equations give the zero function, and is preserved by linear combinations. For multiplication by $X_j$, if the predecessor is represented by the zero combination, do nothing. Otherwise add $j$ to $S$, making the multiplier constant. The representations of all earlier rows remain valid.

For coefficients $c$, set
$$
 C_{ijk}(c)=\sum_h c_h A_{hi}A_{hj}A_{hk}.
$$
The mixed third difference of the predecessor on three distinct free axes at the origin of the slice is $6C_{ijk}(c)$. A nonzero value requires a displayed monomial whose support **outside** $S$ is exactly $\{i,j,k\}$. Any additional free variable would be zero at all eight test points. Thus distinct unordered triples charge distinct terms. Multiplication by a variable preserves the number of terms in the literal polynomial.

Set $N=\lfloor n/4\rfloor$. Suppose every $c\ne0$ gives at least $N^3/1024$ nonzero entries on every box $X\times Y\times Z$ with three disjoint coordinate sets of size $N$. As long as fewer than $N$ axes have been fixed we can choose such a box on the remaining axes. Every charged multiplication costs at least $N^3/1024$. A quadratic target cannot occur before $N$ axes have been fixed. A nonzero representing combination would have a nonzero mixed third difference and a zero combination would vanish at $x$. Hence the multiplication lines alone cost at least $N^4/1024$.

## The box estimate

Write $s=|\operatorname{supp}c|$. For $s\le r_0=\lfloor n/(32(H+1))\rfloor$ apply the same simultaneous submatrix estimate, now with $r_0$ rows and $t=\lfloor n/8\rfloor$ columns. Fix $h$ with $c_h\ne0$. There are at least $N-t$ choices in each of $X,Y$ for which $A_{hi}$, respectively $A_{hj}$, is nonzero. For each resulting pair, the nonzero combination $(c_l A_{li}A_{lj})_l$ has at most $r_0$ active labels, so it has at least $N-t$ nonzero responses on $Z$. This gives at least $(N-t)^3$ entries. [small_cells](SmallMix.lean) and [asymptotic_reduction](Gap.lean) include this argument.

### Many active labels

[Windows](Windows.lean) uses independent cyclic shifts for the averaging step, which give the same one-position marginals as uniform subsets. It also checks surjectivity of the sampling map, absorbing the nonzero weights into the third set of columns. [RankOne](RankOne.lean) and [RankTail](RankTail.lean) prove the two rank estimates. [ThirdSlice](ThirdSlice.lean) and [Subbox](Subbox.lean) handle the third part. [Select](Select.lean) and [Uniform](Uniform.lean) count all choices. [Products](Products.lean) combines the bounds and proves the asymptotic statements.

Fix $c$ with $s>r_0$, so $s=\Omega_\kappa(n)$, and fix the box. Take $b=\min(N,\lfloor\sqrt s\rfloor)$. If the entire box has fewer than $N^3/1024$ nonzero entries, some $b$-element subsets of $X,Y$, with all of $Z$, have fewer than $b^2N/1024$ nonzero entries. This follows by averaging over the two independent uniform subsets. It suffices to union bound over the choices. Fix these subsets for now.

On the first two parts of this subbox the $s$ relevant rows give independent uniform pairs $x_h,y_h\in\mathbb F_q^b$. Let $R$ be the dimension of the span of the $s$ rank-one matrices $x_hy_h^\top$. The coefficients $c_h$ are nonzero on these labels and therefore do not change the span.

**Rank estimate.** For a fixed subspace $U$ of dimension at most $b^2/8$, a fresh rank-one matrix belongs to $U$ with probability at most $2q^{-b/2}$. For each $x$, let $Y_x=\{y:xy^\top\in U\}$. The vectors $x$ for which $\dim Y_x>b/2$ span a space of dimension at most $b/2$. Otherwise choose more than $b/2$ independent such vectors. The spaces $xY_x^\top$ for the chosen vectors form a direct sum in $U$, by applying the corresponding dual coordinate functionals on the left. Their dimensions would sum to more than $b^2/4$. Thus the chance of such an $x$ is at most $q^{-b/2}$, and for all other $x$ the conditional chance of membership is at most $q^{-b/2}$.

If $R<b^2/8$, some subset of fewer than $b^2/8$ rows spans the others. Fix the subset, expose it, and apply the estimate independently to the rest. Since $b^2\le s$, the failure probability is at most
$$
  2^s (2 q^{-b/2})^{7s/8} = q^{-\Omega(bs)}
$$
for sufficiently large $n$. Choosing a subset before the exposure accounts for the dependence of a basis on the rows.

**Third part.** If $R\ge b^2/8$, condition on all the first two parts. The $N$ slices along the remaining axes are independent uniform members of that same $R$-dimensional span, since the columns on $Z$ are independent and uniform. For any specified allowed set of at most $b^2N/1024$ entries across all slices there are at most $q^{b^2N/1024}$ arrays supported there, out of $q^{RN}$ equally likely arrays. A union bound over the allowed sets costs at most $2^{b^2N}$. The conditional probability of too few nonzero entries is at most
$$
   2^{b^2N}q^{b^2N/1024-RN}=q^{-\Omega(b^2N)}.
$$

**Uniformity.** At fixed $s$, the number of choices of coefficients, box and subbox is at most
$$
 (mq)^s\, n^{3N}\, 2^{2N} = q^{O_\kappa(s+n)}.
$$
Both exponents in the probability estimates grow faster than $s+n$ uniformly. Indeed $b\to\infty$ uniformly, $s\gtrsim_\kappa n$, and $b^2N/s\gtrsim\min(n,n^3/m)\to\infty$. Summing over at most $m\le n^3$ choices of $s$ leaves a negligible failure probability. This uses independence only between disjoint groups of entries of the original matrix.

## Where the argument stops

The quartic argument charges each newly fixed variable while the trace is a linear combination of the inputs. A straightforward next step would allow linear polynomial multipliers. Multiplying one cubic by one variable produces at most order $n^3$ terms, and fixing that variable to zero kills the entire leading part. A uniform lower bound of order $n^4$ for all nonzero quartic combinations would therefore fail.

The [rank reduction](rank-reduction.md) retains a family of coordinate sets. For the [test with one extra order](pair-test.md), it now suffices to control the simultaneous coefficient equations modulo the shifted commutations, uniformly over families selected after seeing the matrix. At order three, [the new test](LogSplit.lean) absorbs the discarded six-sets into a bound on exceptions. Controlling the remaining simultaneous equations is open.

## Verification

The parent project supplies the Lean and Mathlib pins. After building the parent companion, run the following from the parent directory.

```sh
lake env python3 -u extension/verify.py
```

Use the additional flag `--wide` to check the bounded-error work alone. By default the script compiles all extension sources with two Lean threads per process in a fresh directory under `extension/.lake/`, checks that the sources remained unchanged, prints the axioms of the main declarations and exports them for kernel replay. It requires the pinned tools `lean`, `leanexport`, `leanchecker-paranoid`, and `leanchecker` on PATH. The script uses the parent modules built by Lake and their pinned Mathlib dependencies. The replay tools both invoke Lean’s kernel.

Verification on 14 December 2026 rebuilt 71 modules in a clean run, then the five modules from `ThinDetects` through `LogSplit` in a separate run. Both kernel replay commands accepted the combined export. Those 105 audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The estimates assumed by `gap_if_rank_rare`, `gap_if_higher_rare` and `gap_if_exact` are open.

The separate bounded-error audit on 14 December 2026 rebuilt all eleven Wide modules from source. All 47 theorems and lemmas depend only on `propext`, `Classical.choice` and `Quot.sound`. Both Lean kernel replay commands accepted their export.
