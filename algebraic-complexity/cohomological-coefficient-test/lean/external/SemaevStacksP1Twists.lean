module

public import SemaevStacksBoxMonoidal
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import StacksFrontier.AlgebraicGeometry.ProjTwistDegreeOneCover.Basic

/-! Twist addition on the projective line. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open SemaevGeometry.StacksProduct

universe u

attribute [local instance] MvPolynomial.gradedAlgebra strictModules

namespace SemaevGeometry.StacksP1

variable {R : Type u} [CommRing R]

/-- The coordinate opens of the projective line give a degree-one cover. -/
theorem projectiveLineDegreeOneCover : DegreeOneCover (polyGrading R 1) := by
  refine top_le_iff.1 ?_
  rw [← iSup_basicOpen_X_eq_top R 1]
  exact iSup_le fun i => le_iSup_of_le ⟨MvPolynomial.X i, X_mem_one R 1 i⟩ le_rfl

set_option backward.isDefEq.respectTransparency false in
/-- Twist addition, with the target degree written as the desired coefficient degree. -/
def coefficientTwistTensorIso (a e : ℤ) (d : ℕ) (h : a + (d : ℤ) = e) :
    (let X := AlgebraicGeometry.Proj (polyGrading R 1)
     @MonoidalCategoryStruct.tensorObj X.Modules _ (strictModules X).toMonoidalCategoryStruct
       (twistingSheaf (polyGrading R 1) a) (twistingSheaf (polyGrading R 1) (d : ℤ))) ≅
        twistingSheaf (polyGrading R 1) e :=
  twistMultiplicationIso (polyGrading R 1) projectiveLineDegreeOneCover a d ≪≫
    eqToIso (congrArg (twistingSheaf (polyGrading R 1)) h)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- When the target is written as the sum, the comparison has the usual multiplication map. -/
theorem coefficientTwistTensorIso_refl_hom (a : ℤ) (d : ℕ) :
    (coefficientTwistTensorIso (R := R) a (a+d) d rfl).hom =
      Stacks.AlgebraicGeometry.ProjInvertibleLocus.twistMultiplicationMap (polyGrading R 1) a d := by
  simp only [coefficientTwistTensorIso, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id]
  rfl

end SemaevGeometry.StacksP1

#print axioms SemaevGeometry.StacksP1.coefficientTwistTensorIso

#print axioms SemaevGeometry.StacksP1.coefficientTwistTensorIso_refl_hom
