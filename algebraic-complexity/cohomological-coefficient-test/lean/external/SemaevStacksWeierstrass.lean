module

public import SemaevAbscissa
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassCubicCharts

/-!
# Weierstrass charts of the concrete abscissa cover

The finite quadratic chart is the usual affine Weierstrass chart. The
localized reciprocal chart is an open neighborhood of the plane origin.
-/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory Polynomial
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

universe u
variable {R : Type u} [CommRing R]

private theorem shortPlaneYPolynomial (W : WeierstrassCurve R)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) :
    chartYPolynomial W = planeInfinityPolynomial W.a₄ W.a₆ := by
  simp [chartYPolynomial, planeInfinityPolynomial, short₁, short₂, short₃]

/-- Identification of the finite chart ring with the ordinary Weierstrass
coordinate ring. -/
noncomputable def shortFiniteRingEquiv (W : WeierstrassCurve R)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) :
    W.toAffine.CoordinateRing ≃+* AbscissaChart (finiteEquation W.a₄ W.a₆) :=
  (AdjoinRoot.algEquivOfEq R[X] _ _
    (shortWeierstrassPolynomial W.toAffine short₁ short₂ short₃)).toRingEquiv

/-- The quadratic finite chart as an open subscheme of the actual plane cubic. -/
noncomputable def finiteChartToPlane (W : WeierstrassCurve R)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) :
    Spec (CommRingCat.of (AbscissaChart (finiteEquation W.a₄ W.a₆))) ⟶ projOf W :=
  Spec.map (shortFiniteRingEquiv W short₁ short₂ short₃).toCommRingCatIso.hom ≫ chartZ W

instance (W : WeierstrassCurve R) (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) :
    IsOpenImmersion (finiteChartToPlane W short₁ short₂ short₃) := by
  rw [finiteChartToPlane]
  infer_instance

/-- The reciprocal chart near infinity as an open subscheme of the plane
cubic. The intervening localization is at a factor equal to one at the origin. -/
noncomputable def originChartToPlane (W : WeierstrassCurve R)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) :
    Spec (CommRingCat.of (QuarticOriginOpen W.a₄ W.a₆)) ⟶ projOf W :=
  Spec.map (planeOriginOpenEquiv W.a₄ W.a₆).toCommRingCatIso.hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap (PlaneInfinityChart W.a₄ W.a₆) (PlaneOriginOpen W.a₄ W.a₆))) ≫
    Spec.map (AdjoinRoot.algEquivOfEq R[X] _ _
      (shortPlaneYPolynomial W short₁ short₂ short₃)).toRingEquiv.toCommRingCatIso.hom ≫ chartY W

instance (W : WeierstrassCurve R) (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0) :
    IsOpenImmersion (originChartToPlane W short₁ short₂ short₃) := by
  rw [originChartToPlane]
  infer_instance

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.finiteChartToPlane
#print axioms SemaevGeometry.Abscissa.originChartToPlane
