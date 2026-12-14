module

public import SemaevStacksMixedSectionCompatibility
public import SemaevStacksSignedProjectiveTwists
public import SemaevStacksFoldTensorIso
public import SemaevStacksP1Twists

/-! Coefficient twists in the order of the signed-divisor calculation. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover
open Stacks.AlgebraicGeometry.ProjPolyChart
open SemaevGeometry.StacksP1 SemaevGeometry.StacksFibreVanishing
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra strictModules

variable {K : Type u} [Field K]
variable {U V : Type u} {k m : ℕ}

/-- The target twist of the coefficient map equals the bundle in the vanishing theorem. -/
theorem mixedFactors_eq_signedProjectiveTwist
    (angular : U ≃ Fin k) (exterior : V ≃ Fin (m+1)) (a b : ℕ) :
    mixedFactors K (mixedSignedOrder angular exterior) a b =
      signedProjectiveTwist K k m ((a : ℤ) + 2) (b : ℤ) := by
  funext i
  change twistingSheaf (polyGrading K 1)
      (mixedTwistDegree (mixedSignedOrder angular exterior) a b i) =
    twistingSheaf (polyGrading K 1) (signedProjectiveDegree k m ((a : ℤ) + 2) (b : ℤ) i)
  congr 1
  rw [signedProjectiveDegree_eq_mixed, mixedTwistDegree]
  cases (mixedSignedOrder angular exterior).symm i with
  | inl => exact topTwist_eq_neg a
  | inr => rfl


/-- In the signed-fibre order, the target of the tensor comparison is exactly
the exterior product used for vanishing on the signed divisor. -/
def foldMixedSignedTensorIso (angular : U ≃ Fin k) (exterior : V ≃ Fin (m+1)) (a b d : ℕ) :
    (let X := (foldProduct (coefficientLine K) (k+m+1)).left
     letI : MonoidalCategory X.Modules := strictModules X
     foldBox (coefficientLine K) (mixedFactors K (mixedSignedOrder angular exterior) (a+d) b) ⊗
       foldBox (coefficientLine K)
         (fun _ : Fin (k+m+1) => twistingSheaf (polyGrading K 1) (d : ℤ))) ≅
      foldBox (coefficientProjectiveLine K) (signedProjectiveTwist K k m ((a : ℤ)+2) ((b+d : ℕ) : ℤ)) :=
  foldMixedTensorIso (mixedSignedOrder angular exterior) a b d ≪≫
    eqToIso (congrArg (foldBox (coefficientLine K)) (mixedFactors_eq_signedProjectiveTwist angular exterior a (b+d)))

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.mixedFactors_eq_signedProjectiveTwist
#print axioms SemaevGeometry.StacksProduct.foldMixedSignedTensorIso
