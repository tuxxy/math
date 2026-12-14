module

public import SemaevStacksPaperCoordinates
public import SemaevStacksRectangularBridge

/-! Convert the signed-divisor cohomology test into the paper's rectangular test. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory TopologicalSpace
open SemaevGeometry.StacksFibreVanishing SemaevLastFall
open SemaevLastFall.RectangularTensor
open scoped Classical

variable {K : Type} [Field K]
variable [IsSeparated (StacksP1.projectiveLineOver K)]
variable [QuasiCompact (StacksP1.projectiveLineOver K)]

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to check multiplication by the actual retained section in
cohomological degree equal to the number of tested axes. -/
theorem paperRectangularInjectivity_of_retainedCohomology
    (W : WeierstrassCurve.Affine K) (n : ℕ) (large : 4 ≤ n+1)
    (cohomology : ∀ (t : K) (selected tested : Finset (Fin (n+1)))
      (included : tested ⊆ selected) (size : selected.card = paperMaskCount (n+1)+1)
      (_testedBound : tested.card ≤ paperMaskCount (n+1)) (_active : tested.Nonempty)
      (i : SliceExterior selected),
      let a := paperGridSize (n+1)-(paperMaskCutoff (n+1)+1+paperSourceDegree (n+1))-1
      let Z := foldProduct (coefficientLine K) (tested.card + paperSliceFreeExterior n + 1)
      let axes := paperSignedRetainedAxes large included size
      Function.Injective ((Hfunctor Z.left.ringCatSheaf ⊤ tested.card).map
        (retainedSectionMultiply (recursiveSemaevAt n W t) included axes a
          (paperMaskCutoff (n+1)) (paperSourceDegree (n+1)) i))) :
    PaperRectangularInjectivity W n := by
  apply paperRectangularInjectivity_of_separated W n large
  intro draw selected tested included size testedBound active b d a p fits
  let axes := paperSignedRetainedAxes large included size
  let i := Classical.choice (paperSliceExterior_nonempty large selected size)
  apply injective_retainedSourceMap p included axes a b d fits i
  have sizeEq : a = paperGridSize (n+1)-(b+1+d)-1 := by
    simp only [a, sampleGrid_card]
  rw [sizeEq, sum_mixedCohomologyDegree, Fintype.card_coe]
  exact cohomology draw.1 selected tested included size testedBound active i

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.paperRectangularInjectivity_of_retainedCohomology
