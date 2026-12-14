# Degree and proof size for ternary-error LWE

Tux Pacific · Lean companion

This page covers the ternary case. For the main [bounded-error result](../README.md), see the [proof guide](extension/bounded-errors.md) and [Lean theorem](extension/WideIntervals.lean#L65). The default build includes both families of theorems.

[Combined theorem](TernaryLWEUpper.lean) · [Polynomial size](TernaryLWESampleGap.lean) · [Lower bound](TernaryLWEAsymptotic.lean) · [Simultaneous conclusions](TernaryLWEMain.lean) · [Explicit proof lists](TernaryLWE.lean) · [Degree note](ternary-lwe-growing-degree.md) · [Proof-size note](ternary-lwe-proof-size.md)

## Sample complexity

Fix a prime modulus sequence $q=n^{\kappa+o(1)}$ with $\kappa>0$. The matrix has independent uniform entries in $\mathbb F_q$. We use the original secret coordinates, the cubic sample equations and the field equations. We measure the number of nonzero monomials across the displayed lines, counting repetitions. All probability statements below hold simultaneously for every right-hand side, except on a fraction of matrices eventually at most $n^{-a}$ for each fixed natural $a$.

* **Below cubic order**, when $m/n\to\infty$ and $m=o(n^3)$, every fixed degree cap eventually fails to derive any nonzero polynomial of degree at most two.
* **At cubic order**, for each fixed positive integer $k$, $m\ge (1+1/k)\binom{n+2}{3}$ suffices for degree-four proofs of each planted secret coordinate and of $1$ on each inconsistent instance. Each proof has at most $625(n+5)^{12}$ monomial occurrences. This is a loose explicit estimate. The two regimes give matching sample order for bounded degree. They leave the sharp constant open.
* **Without a degree cap**, under the same lower-side assumptions with $m=o(n^3/\log^9 n)$, every fixed polynomial size bound eventually fails even for one nonzero consequence of degree at most two. The interval up to cubic sample order remains open for polynomial size.

The [combined theorem](TernaryLWEUpper.lean) is named `TernaryLWE.asymptotic_sandwich`. Its two sample counts refer to separate matrices of the corresponding sizes. The [size corollary](TernaryLWESampleGap.lean) is `TernaryLWE.no_polynomial_size`.

## Upper bound

Write $M=\binom{n+2}3$. A nonzero functional that annihilates the sampled leading cubes gives a nonzero homogeneous cubic in the row coordinates by polarization in characteristic greater than three. At most $q^M$ tests are possible. Each test vanishes on all $m$ rows with probability at most $(3/q)^m$. Including the collision bound, [the finite estimate](TernaryLWEUpper.lean) is
$$
  \Pr[\text{failure}]\le q^M(3/q)^m + (q^n-1)(5/q)^m.
$$
Only the original rows are sampled. The right-hand side is arbitrary.

[Spanning](TernaryLWECubicSpan.lean) reduces each degree-three polynomial to a quadratic modulo the degree-four space. [The splitting argument](TernaryLWEFour.lean) starts with a missing affine target and enlarges the space while keeping the target missing. At each row, interpolation on the three roots chooses a linear factor. The cubic reduction lets the enlarged space remain closed under multiplication of a degree-three predecessor by a linear polynomial. After all rows, a separating functional gives a solution violating the target. The no-collision event rules out both a second planted solution and a nonzero homogeneous solution with zero constant coordinate.

[Compression](TernaryLWEShortScript.lean) chooses a maximal collection of linearly independent derived rows. Spelling out the required linear combinations yields a list in the same polynomial calculus as the lower bound. It gives a separate proof for each target.

For context, [Cueto Noval, Merz, Stählin and Ünal, §5](https://opencryptology.org/2025/415/versions/20250312T182005Z.pdf) study spanning of powers of linear forms for bounded errors. [Salizzoni, Theorem 3.8](https://arxiv.org/pdf/2304.13485) gives a general degree-of-regularity bound. The Lean proof here derives the needed degree-four conclusion directly.

## Why the size question remains open

[The mask obstruction](TernaryLWESampleGap.lean) concerns arguments that delete variables to kill every large support while retaining at least $\lfloor n/4\rfloor$ coordinates. Partition the variables into blocks of at most $8s$ and take all $s$-subsets inside the blocks. For $16s\le n$, some such subset survives every allowed mask. The family has at most $n2^{8s}$ members, polynomial for $s=O(\log n)$. Size and support cardinalities alone cannot ensure the required deletion. A successful proof might obey further algebraic restrictions. This example constructs no such proof.

## Lower bound

Let the modulus be prime with $\log q/\log n\to\kappa>0$, and assume $m/n\to\infty$ and $m/n^3\to0$. For independent uniform rows of $A$ over $\mathbb F_q$, take the inputs
$$
 (A_i x-b_i)^3-(A_i x-b_i),\qquad x_j^q-x_j .
$$
The [input definitions](TernaryLWERestriction.lean) use the product over the entire field for the second family. The identity with the displayed field equations is [proved in Lean](TernaryLWEConsequences.lean).

In `TernaryLWE.asymptotic_bounds` we prove that some $c_\kappa>0$ works for every such sequence of moduli and row counts. Write
$$
 D=\left\lfloor c_\kappa \max\left\{
 (n^2/m)^{1/4},\ (n^3/m)^{1/9},\ (n^3/(m\log^2 n))^{1/7}
 \right\}\right\rfloor.
$$
Then $D\to\infty$. For all sufficiently large $n$, the fraction of matrices failing any of the following conclusions is at most $n^{-D}$. The theorem also gives a bound of $n^{-a}$ eventually for each fixed natural $a$. We express probabilities as inequalities on finite counts.

* For **every** right-hand side and every cap $d\le D$, the capped space equals the span of direct input multiples of degree at most $d$. It contains no nonzero polynomial of degree at most two.
* For **every** right-hand side, every expanded polynomial-calculus proof of a nonzero polynomial of degree at most two contains at least $2^{s-3}$ distinct monomial supports of cardinality at least $s=\lceil D/2\rceil$. Its total monomial count with repetition is at least as large. This bound applies without imposing a cap on the proof.
* For every planted secret and ternary error vector the planted solution is unique. The secret-coordinate equations belong to the ideal and are missing at cap $D$. On an inconsistent instance the same holds for $1$. In both cases the last-fall degree exceeds $D$.

The [event](TernaryLWEMain.lean) is named `Bounds A D`. Its `expanded` field uses a list covering the rows used as multiplication predecessors. The stronger accounting lets us count a reused row just once. [Bounds.script](TernaryLWE.lean) applies this to ordinary lists of inputs, linear combinations and multiplications by a variable. It counts every displayed row, including repetitions, and can target any line of the list. [Bounds.exponential](TernaryLWE.lean) gives the simpler $2^{\lfloor D/4\rfloor}$ bound for $D\ge12$.

## Proof guide

| Step | Lean source |
| --- | --- |
| Make the graded kernel condition precise, lift both types of relations, and handle reuse across the field degree | [Filtration](TernaryLWEFiltration.lean) · [Relations](TernaryLWESyzygy.lean) · [Capped degree](TernaryLWEDegree.lean) |
| Prove exactness for internal rows and combine small block sets | [Division](TernaryLWEDivision.lean) · [Internal rows](TernaryLWEInternal.lean) · [Block peeling](TernaryLWEBlocks.lean) |
| Construct the projections | [Differences](TernaryLWEDifference.lean) · [Leading coefficient](TernaryLWEMixed.lean) · [Support](TernaryLWESupport.lean) · [Sweep](TernaryLWESweep.lean) · [Sections](TernaryLWESections.lean) |
| Exhibit witnesses and count sparse choices | [Labels](TernaryLWEWitness.lean) · [Dense](TernaryLWEDense.lean) · [Sparse](TernaryLWESparse.lean) · [Counting](TernaryLWECounting.lean) |
| Produce and transfer the determinant test | [Cubic families](TernaryLWECubicFamily.lean) · [One grade](TernaryLWEGradeGuard.lean) · [All grades](TernaryLWEAllGrades.lean) · [Scalar extension](TernaryLWEScalars.lean) · [Change of variables](TernaryLWEChange.lean) · [Perturbation](TernaryLWEPerturb.lean) · [Random rank](TernaryLWERandomRank.lean) |
| Transfer degree to proof size | [Replay](TernaryLWERestriction.lean) · [Masks](TernaryLWEMasks.lean) · [Basis conditioning](TernaryLWEBasis.lean) · [Counting](TernaryLWESizeTransfer.lean) |
| Prove ideal membership and count exceptional solutions | [Consequences](TernaryLWEConsequences.lean) · [Solutions](TernaryLWESolutions.lean) |
| Combine the bounds and recover the real-valued cutoff | [Finite estimates](TernaryLWEFinite.lean) · [Integer scales](TernaryLWEScales.lean) · [Failure bound](TernaryLWEGrowing.lean) · [Real roots](TernaryLWERoots.lean) · [Asymptotics](TernaryLWEAsymptotic.lean) |

The formal argument differs from the notes in several places.

1. We use division on the prime grid and three finite differences. On an axis power of order $j$ the relevant coefficient is $j(j-1)(j-2)$, a unit for $3\le j<q$. We remove the possible leading powers in order. Missing an incident block kills one difference.
2. We expand Vandermonde labels into base-field coordinates. For the sparse witness we count subsets of a fixed size. This gives an explicit sufficient inequality proved at the required scale.
3. We keep the original grid when extending coefficients. We pad the witness, use one determinant per grade and perturb the singular packing map $L$ to $L+zI$. The identity $L^2=\theta L$ excludes at most two scalar values for invertibility. We account for these values in the polynomial zero bound.
4. The proof-size transfer uses all retained dimensions from $n/4$ to $n$. It pays a factor of 32 in the bound on the exceptional fraction. The constants in the final cutoff absorb this cost.

## Build and audit

The project pins Lean 4.37.0-rc1 and Mathlib in `lean-toolchain` and `lake-manifest.json`. With Elan installed, run the following from this directory.

```sh
lake exe cache get
lake build
lake env lean --stdin <<'LEAN'
import TernaryLWESampleGap
#print axioms TernaryLWE.asymptotic_sandwich
#print axioms TernaryLWE.cubic_samples
#print axioms TernaryLWE.degree_four_size
#print axioms TernaryLWE.no_polynomial_size
#print axioms TernaryLWE.mask_obstruction_log
#print TernaryLWE.Bounds
#check TernaryLWE.asymptotic_bounds
#print axioms TernaryLWE.asymptotic_bounds
#print axioms TernaryLWE.growing_bounds
#print axioms TernaryLWE.Bounds.script
#print axioms TernaryLWE.Bounds.exponential
LEAN
```

The audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. The verification here used the pinned Lean compiler directly and the matching cached Mathlib revision. No external project sources are needed after fetching the pinned dependencies.

## Scope

These results concern the direct secret-coordinate encoding and expanded polynomial calculus. They give no general running-time or lattice-security bound. The additional discussions of auxiliary variables, changes of proof coordinates, fixed moduli and larger decoder-scale bounds in the notes are outside the main formal theorem.

Further notes cover [error coordinates](lwe-coefficient-test.md), [fixed degrees](ternary-lwe-degree-lower-bound.md), [refutation reductions](ternary-lwe-refutation-reductions.md) and [odd recovery](ternary-lwe-odd-recovery-criterion.md). The shared files `SemaevLastFall`, `SemaevCapped` and `SemaevGridReduction` come from companion revision `79b5c67e065096d945967cedf1cbb5be312152ef`.
