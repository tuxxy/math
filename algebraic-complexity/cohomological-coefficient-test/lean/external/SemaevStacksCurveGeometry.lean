module

public import SemaevStacksProjectiveLine
public import SemaevCurveIntegral
public import SemaevCurveNegation
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced

/-! Properness and geometric integrality for the same concrete curve used
in the signed-sum construction. -/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory

universe u

/-- The glued curve is proper since its abscissa map is finite. -/
theorem gluedCurveStructure_isProper {R : Type u} [CommRing R] [Nontrivial R] (a b : R) :
    IsProper (gluedCurveStructure a b) := by
  rw [gluedCurveStructure_eq]
  let := abscissaProjection_finite a b
  let := gluedLineStructure_isProper R
  infer_instance

/-- The concrete curve is geometrically integral over an algebraically closed field. -/
theorem gluedCurveStructure_geometricallyIntegral {K : Type u} [Field K] [IsAlgClosed K]
    (a b : K) : GeometricallyIntegral (gluedCurveStructure a b) := by
  let := gluedCurve_isIntegral a b
  let := geometricallyReduced_of_isReduced (gluedCurveStructure a b)
  let := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed K (gluedCurve a b)
    (gluedCurveStructure a b)
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

theorem gluedCurve_isVariety {K : Type u} [Field K] (a b : K) :
    IsVariety K (gluedCurveStructure a b) := by
  let : IsProper (gluedCurveStructure a b) := gluedCurveStructure_isProper a b
  let : IsIntegral (gluedCurve a b) := gluedCurve_isIntegral a b
  exact IsVariety.mk

/-- The finite surjective abscissa map identifies the dimension of the concrete
curve with that of the projective line. -/
theorem gluedCurve_isCurve {K : Type u} [Field K] (a b : K) :
    IsCurve K (gluedCurveStructure a b) := by
  let := abscissaProjection_finite a b
  let := abscissaProjection_surjective a b
  refine (isCurve_iff K (gluedCurveStructure a b)).mpr ⟨gluedCurve_isVariety a b, ?_⟩
  rw [topologicalKrullDim_eq_of_isIntegralHom_of_surjective (abscissaProjection a b)]
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso (gluedLineIsoProjectiveLine K)).isHomeomorph]
  simpa using Stacks.ProjectiveSpace.topologicalKrullDim_proj K (Fin 2)

/-- The concrete curve used in the signed sum has dimension at most one. -/
theorem curveOverBase_topologicalKrullDim_le_one {K : Type u} [Field K] (a b : K) :
    topologicalKrullDim (curveOverBase a b).left ≤ 1 := by
  let _ : IsCurve K (curveOverBase a b).hom := gluedCurve_isCurve a b
  exact (IsCurve.topologicalKrullDim_eq_one (f := (curveOverBase a b).hom)).le

/-- Once its scheme operations are installed, this proper curve satisfies the
abelian-variety hypotheses of the theorem of the cube. -/
theorem gluedCurve_isAbelianVariety {K : Type u} [Field K] [IsAlgClosed K] (a b : K)
    [GrpObj (Over.mk (gluedCurveStructure a b))] :
    Stacks.Groupoids.IsAbelianVariety K (Over.mk (gluedCurveStructure a b)) := by
  let : IsProper (gluedCurveStructure a b) := gluedCurveStructure_isProper a b
  let : IsVariety K (gluedCurveStructure a b) := gluedCurve_isVariety a b
  have hp : IsProperVariety K (gluedCurveStructure a b) := IsProperVariety.mk
  exact (Stacks.Groupoids.isAbelianVariety_iff K (Over.mk (gluedCurveStructure a b))).mpr
    ⟨hp, gluedCurveStructure_geometricallyIntegral a b⟩

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.gluedCurveStructure_geometricallyIntegral
#print axioms SemaevGeometry.Abscissa.gluedCurve_isAbelianVariety
#print axioms SemaevGeometry.Abscissa.gluedCurve_isCurve
#print axioms SemaevGeometry.Abscissa.curveOverBase_topologicalKrullDim_le_one
