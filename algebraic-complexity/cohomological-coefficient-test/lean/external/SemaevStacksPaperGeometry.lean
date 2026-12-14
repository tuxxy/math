module

public import SemaevStacksPaperCoefficient
public import SemaevStacksPaperSection

/-! Specialize the vanishing argument to the actual Semaev coefficient map. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.SheafOfModules (pullbackPicardClass)
open SemaevGeometry.Abscissa SemaevGeometry.SchemeFibre SemaevGeometry.StacksFibreVanishing
open SemaevGeometry.StacksPicardDiagonal SemaevLastFall
open scoped CategoryTheory.MonObj MonoidalCategory Classical

attribute [local instance] MvPolynomial.gradedAlgebra strictModules
attribute [local instance] gluedCurveStructure_isProper gluedCurveStructure_flat
  gluedCurveStructure_universallyOpen

variable {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]

set_option backward.isDefEq.respectTransparency false in
theorem paperRectangularInjectivity_of_originGeometry
    {p : ℕ} [Fact p.Prime] [CharP K p] (two : (2 : ZMod p) ≠ 0)
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (cube : letI := weierstrassAbelianGrpObj W h₁ h₂ h₃
      Stacks.Groupoids.HasTheoremOfTheCube (curveOverBase W.a₄ W.a₆))
    (dim : topologicalKrullDim (curveOverBase W.a₄ W.a₆).left ≤ 1)
    (degreeOne :
      letI := weierstrassAbelianGrpObj W h₁ h₂ h₃
      let E := curveOverBase W.a₄ W.a₆
      let _ : IsProper E.hom := gluedCurveStructure_isProper W.a₄ W.a₆
      let o : (𝟙_ (Over (Spec (.of K)))) ⟶ E := 1
      let _ := weierstrassAbelian_one_isEffectiveCartier W h₁ h₂ h₃
      @invertibleCurveDegree K _ E.left E.hom _ dim (Stacks.Divisors.invertibleSheaf' o.left.ker)
        (Stacks.Divisors.invertibleSheaf_isInvertible o.left.ker) = 1)
    (abscissaClass :
      letI := weierstrassAbelianGrpObj W h₁ h₂ h₃
      let E := curveOverBase W.a₄ W.a₆
      let o : (𝟙_ (Over (Spec (.of K)))) ⟶ E := 1
      let _ := weierstrassAbelian_one_isEffectiveCartier W h₁ h₂ h₃
      pullbackPicardClass (abscissaProjectiveOver W.a₄ W.a₆).left (twistingSheaf (polyGrading K 1) 1)
        (StacksProjectiveTwist.isInvertible_twistingSheaf K 1 1) =
          (2 : ℤ) • Stacks.Divisors.picardClass o.left.ker)
    (n : ℕ) (large : 4 ≤ n+1) : PaperRectangularInjectivity W n := by
  let _ : IsProper (StacksP1.projectiveLineOver K) := projectiveLineStructure_isProper K
  apply paperRectangularInjectivity_of_retainedCohomology W n large
  intro t selected tested included size testedBound active i
  exact injective_Hgroup_map_paperRetainedSection two W h₁ h₂ h₃ cube dim degreeOne
    abscissaClass n large t selected tested included size testedBound active i

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.paperRectangularInjectivity_of_originGeometry
