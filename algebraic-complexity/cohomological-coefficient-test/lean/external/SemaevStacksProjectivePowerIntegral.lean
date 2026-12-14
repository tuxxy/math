module

public import SemaevRationalMorphisms
public import SemaevStacksProjectiveLine
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! Integrality of the projective-line product carrying the coefficient section. -/

public section

namespace SemaevGeometry.SchemeFibre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SemaevGeometry.Abscissa

universe u

/-- The product of coefficient projective lines is integral. -/
theorem projectiveLinePower_isIntegral {K : Type u} [Field K] [IsAlgClosed K] (n : ℕ) :
    IsIntegral (power (Over.mk (projectiveLineStructure K)) n).left := by
  let f := projectiveLineStructure K
  let := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj K 1
  let := geometricallyReduced_of_isReduced f
  let := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed K _ f
  let : GeometricallyIntegral f :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f
  let : IsProper f := projectiveLineStructure_isProper K
  have flat : Flat f := by infer_instance
  have uopen : UniversallyOpen f := by infer_instance
  have finiteType : LocallyOfFiniteType f := by infer_instance
  exact @SemaevGeometry.over_power_isIntegral K _ (Over.mk f)
    (show GeometricallyIntegral (Over.mk f).hom from ‹GeometricallyIntegral f›)
    (show Flat (Over.mk f).hom from flat)
    (show UniversallyOpen (Over.mk f).hom from uopen)
    (show LocallyOfFiniteType (Over.mk f).hom from finiteType) n

end SemaevGeometry.SchemeFibre

#print axioms SemaevGeometry.SchemeFibre.projectiveLinePower_isIntegral
