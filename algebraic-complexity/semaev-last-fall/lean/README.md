# Lean companion to The Last-Fall Degree of Semaev Systems on Random Shared Grids

Tux Pacific · tux@entropy.xyz

- [SemaevLastFall.lean](SemaevLastFall.lean) follows Sections 2 and 4–6.
  It checks the capped-derivation induction, the polarization arithmetic,
  the support and degree bounds, and the algebra of the interpolation
  readouts.
- [SemaevExample.lean](SemaevExample.lean) follows Section 3.1. It checks
  the nonvanishing on the grid, the inverse-coefficient sum of 6, and the
  five polynomial identities deriving 1 at cap 7. The paper gives the
  leading-monomial argument excluding 1 at cap 6.
- [SemaevCapped.lean](SemaevCapped.lean) and
  [SemaevGridReduction.lean](SemaevGridReduction.lean) formalize literal
  degree-capped closure, normal forms, the deterministic upper bound,
  the projection witness, and the support-invariant induction.
- [SemaevRecursiveSource.lean](SemaevRecursiveSource.lean) and
  [SemaevSourceFaces.lean](SemaevSourceFaces.lean) check the arbitrary-arity
  resultant recursion, its signed-sum zero set, and its leading faces.
- [SemaevStencil.lean](SemaevStencil.lean) and
  [SemaevStencilProbability.lean](SemaevStencilProbability.lean) prove
  nonvanishing of the symbolic readout determinant and bound stencil
  failure under the original sampling law.
- [SemaevFrobenius.lean](SemaevFrobenius.lean) and
  [SemaevEllipticSampling.lean](SemaevEllipticSampling.lean) prove the
  solution-projection tail using the fixed and anti-fixed Frobenius groups.
- [SemaevPaperTheorem.lean](SemaevPaperTheorem.lean) combines the readout
  and projection estimates on the unordered-grid law, conditional on the
  coefficient test and elliptic-curve inputs. It gives the corresponding
  bounds on the uniform mean.
- [SemaevMaskSlice.lean](SemaevMaskSlice.lean) proves the support-invariant
  step conditional on injectivity for slices with at least one tested axis.
- [SemaevRectangularSlice.lean](SemaevRectangularSlice.lean) identifies each such
  slice with the rectangular coefficient test of Section 4.
  [SemaevRectangularDescent.lean](SemaevRectangularDescent.lean) proves that
  injectivity of that map descends from the algebraic closure.
  [SemaevRectangularTensor.lean](SemaevRectangularTensor.lean) identifies each
  coefficient read with the corresponding read of the bounded tensor map.
- [SemaevGeometry.lean](../../cohomological-coefficient-test/lean/SemaevGeometry.lean),
  [SemaevSchemeFibre.lean](../../cohomological-coefficient-test/lean/SemaevSchemeFibre.lean),
  [SemaevSchemeTrace.lean](../../cohomological-coefficient-test/lean/SemaevSchemeTrace.lean), and
  [SemaevCohomology.lean](../../cohomological-coefficient-test/lean/SemaevCohomology.lean) check the grid coefficient
  pairing, the signed-sum fibre decomposition, affine trace splitting,
  and propagation of cohomology vanishing through the filtration.
- [SemaevMultihomogenization.lean](SemaevMultihomogenization.lean) compares
  source evaluations in projective charts, including at infinity.
  [SemaevSignedDivisor.lean](SemaevSignedDivisor.lean) constructs signed-sum
  fibres for a group scheme and identifies the closed support under the
  hypotheses relating its points and the multihomogeneous section to the
  recursive source. [SemaevPolarization.lean](../../cohomological-coefficient-test/lean/SemaevPolarization.lean)
  derives the polarization identity from the cube identity.
- [SemaevIntegralDiagonal.lean](../../cohomological-coefficient-test/lean/SemaevIntegralDiagonal.lean) proves the
  prime-to-characteristic integer diagonalization of the signed-component
  form and the exact factorization given the cube identity.
  [SemaevSchemeMatrix.lean](../../cohomological-coefficient-test/lean/SemaevSchemeMatrix.lean) realizes integer matrices
  on powers of a commutative group scheme and supplies the adjugate identities.
- [SemaevAbscissa.lean](../../cohomological-coefficient-test/lean/SemaevAbscissa.lean) constructs the degree-two model
  of the abscissa cover, proves that it is finite and flat, and computes
  the inverse image of the infinity ideal near the origin.
  [SemaevStacksAbscissa.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksAbscissa.lean) certifies
  finite local freeness of rank two for this model.
  [SemaevOpenGluing.lean](../../cohomological-coefficient-test/lean/SemaevOpenGluing.lean) checks the identification of
  a two-chart gluing from its overlap and covering conditions.
  [SemaevStacksProjectiveLine.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksProjectiveLine.lean)
  identifies the target of the glued abscissa map with the projective line over
  the coefficient field and proves properness.
  [SemaevStacksWeierstrass.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksWeierstrass.lean)
  identifies the affine chart and the origin neighbourhood with open charts
  of the Weierstrass cubic.
  [SemaevTwoTorsionTranslation.lean](../../cohomological-coefficient-test/lean/SemaevTwoTorsionTranslation.lean) verifies
  the local translation formulas and checks that four distinct shifts suffice
  to move any pair into the affine addition domain.
  [SemaevWeightedCurve.lean](../../cohomological-coefficient-test/lean/SemaevWeightedCurve.lean) glues the two projective
  coordinate formulas for a map to the curve.
  [SemaevGlobalTranslation.lean](../../cohomological-coefficient-test/lean/SemaevGlobalTranslation.lean) uses this to
  construct translation by a nonsingular finite two-torsion point as a
  morphism over the base and proves that it realizes elliptic-curve addition
  on rational points.
  [SemaevCurveIntegral.lean](../../cohomological-coefficient-test/lean/SemaevCurveIntegral.lean) proves integrality of
  the glued curve over a field and regularity of the origin's local equation.
  [SemaevStacksCurveGeometry.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksCurveGeometry.lean)
  proves properness, geometric integrality, and dimension one for that curve.
  [SemaevStacksCurveOriginLocal.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksCurveOriginLocal.lean)
  identifies the origin as an effective Cartier divisor whose subscheme is
  isomorphic to the base field's spectrum.
  [SemaevAffineAddition.lean](../../cohomological-coefficient-test/lean/SemaevAffineAddition.lean) constructs addition
  on the open of finite points with distinct abscissae and checks agreement
  with the elliptic-curve point law.
  [SemaevRationalMorphisms.lean](../../cohomological-coefficient-test/lean/SemaevRationalMorphisms.lean) checks
  extensionality and gluing by rational points.
  [SemaevGroupFromPoints.lean](../../cohomological-coefficient-test/lean/SemaevGroupFromPoints.lean) derives the group
  axioms once the operations agree with those of the point group.
  [SemaevCurveNegation.lean](../../cohomological-coefficient-test/lean/SemaevCurveNegation.lean) constructs the zero
  section and negation on the glued curve and checks their point formulas.
  [SemaevShiftedAddition.lean](../../cohomological-coefficient-test/lean/SemaevShiftedAddition.lean) glues the shifted
  affine addition maps. [SemaevWeierstrassGroup.lean](../../cohomological-coefficient-test/lean/SemaevWeierstrassGroup.lean)
  checks the group laws under the required geometric hypotheses.
- [SemaevGlobalTrace.lean](../../cohomological-coefficient-test/lean/SemaevGlobalTrace.lean) glues the normalized affine
  trace to a splitting of sheaves. The
  [Stacks cohomology bridge](../../cohomological-coefficient-test/lean/external/SemaevStacksCohomology.lean) applies this
  to cohomology for finite locally free morphisms of invertible rank.
  [SemaevStacksCartierFiltration.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksCartierFiltration.lean)
  uses a cover of the support by integral Cartier divisors to obtain a
  filtration and propagates vanishing once it is given on the component twists.
  [SemaevStacksP1.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksP1.lean) realizes a grid pairing
  as a class in projective-line cohomology.
  [SemaevStacksProductCover.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksProductCover.lean)
  proves the rank of a power of the cover and the cohomology transfer after
  base change. [SemaevStacksFactorTrace.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksFactorTrace.lean)
  proves that normalized trace of an invertible-rank composite splits the
  required structure unit for its factor.
  [SemaevStacksMatrixTrace.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksMatrixTrace.lean)
  applies this to an integer matrix and its adjugate, conditional on the
  rank of determinant multiplication on the individual factor.
  [SemaevStacksPicardDiagonal.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksPicardDiagonal.lean)
  interprets the cube identity as an identity of actual Picard classes.
  [SemaevStacksCurveDegree.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksCurveDegree.lean)
  proves that a negative-degree invertible sheaf on a proper integral curve
  has zero global sections.
  [SemaevStacksProductSections.lean](../../cohomological-coefficient-test/lean/external/SemaevStacksProductSections.lean)
  proves naturality of external tensor sections under the factor sheaf maps.
  These modules use
  [the Stacks Lean development](https://github.com/AxiomMath/Stacks/tree/c496df0d9beea9deaeabcea8492605f9a0a2313b)
  on its own toolchain pin.

The full lower bound is checked in
[SemaevStacksFullLowerBound.lean](external/SemaevStacksFullLowerBound.lean).
The theorem gives the lower-tail bound at the paper's cutoff for an unordered
uniform shared grid and an independent uniform target. It derives rectangular
coefficient injectivity from the signed-sum divisor vanishing and the
cohomology comparison on the product of projective lines. Its axiom audit
reports only `propext`, `Classical.choice`, and `Quot.sound`.

With [Elan](https://github.com/leanprover/elan) installed, run the following
from this directory. The modules use the pinned Lean and
Mathlib versions.

```sh
lake exe cache get
lake build
```

[The optional AINTLIB bridge](external/SemaevAintlib.lean) checks the
elliptic-curve inputs to the determinant and sampling arguments using a
pinned external development and gives the prime-field bound conditional
on `PaperRectangularInjectivity`. Run `scripts/check-aintlib.sh` to check it.

To check the full lower bound on Lean 4.35, use a clean checkout of the
linked Stacks revision and run the following command from this directory.

```sh
scripts/check-full-lower-bound.sh /path/to/stacks
```

The script builds the required Stacks modules, uses the
[AINTLIB compatibility patch](scripts/aintlib-stacks-compat.patch), and audits
the axiom dependencies of `paperSemaevLowerBound_failure_le_prime`. Use
`--plan` to print the build targets and companion source order.
