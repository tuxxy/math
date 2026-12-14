module

public import SemaevStacksProductPicard
public import SemaevStacksSignedProjectiveTwists
public import SemaevStacksProjectiveTwistPicard

/-! Pullback of the ambient coordinate bundle to the signed-fibre calculation. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksFibreVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SemaevGeometry.SchemeFibre SemaevGeometry.StacksPicardDiagonal SemaevGeometry.StacksProduct
open Stacks.SheafOfModules (picardClass pullbackPicardClass)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K]
variable (E : Over (Spec (CommRingCat.of K)))

/-- The ambient coordinate twist is the sum of its coordinate pullback classes.
The factors of two come from the degree-two pullback of the abscissa line bundle. -/
def signedCoordinateClass {k m : ℕ} (A B : ℤ) (L : E.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible E.left.presheaf E.left.ringCatIsSheaf L) :
    SchemePic (power E (k+m+1)).left :=
  ∑ t : Option (Fin k ⊕ Fin m), (-signedComponentCoordinateWeights k m A B t) •
    pullbackPicardClass (Pi.π (fun _ : Fin (k+m+1) => E)
      (t.elim 0 (fun j => ((finSumFinEquiv : Fin k ⊕ Fin m ≃ Fin (k+m)) j).succ))).left L hL

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of the product twists along the abscissa power has the required coordinate class
once the degree-two pullback is stated on each factor. -/
theorem signedCoordinateClass_of_powerFold_pullback {k m : ℕ} {Y : Over (Spec (CommRingCat.of K))} (f : E ⟶ Y)
    (A B : ℤ) (L : E.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible E.left.presheaf E.left.ringCatIsSheaf L)
    (F : Fin (k+m+1) → Y.left.Modules)
    (hF : ∀ i, Stacks.SheafOfModules.IsInvertible Y.left.presheaf Y.left.ringCatIsSheaf (F i))
    (factor : ∀ t : Option (Fin k ⊕ Fin m),
      pullbackPicardClass f.left (F (signedCoordinateIndex k m t)) (hF (signedCoordinateIndex k m t)) =
        (-signedComponentCoordinateWeights k m A B t) •
          picardClass E.left.presheaf E.left.ringCatIsSheaf L hL) :
    pullbackPicardClass
      (CategoryTheory.Limits.Pi.map (fun _ : Fin (k+m+1) => f) ≫ (powerIsoFold Y (k+m+1)).hom).left
      (foldBox Y F) (isInvertible_foldBox Y (k+m+1) F hF) =
        signedCoordinateClass (k := k) (m := m) E A B L hL := by
  rw [powerFold_pullback_picardClass E f (k+m+1) F hF,
    signedCoordinateClass, ← (signedCoordinateIndex k m).sum_comp]
  apply Finset.sum_congr rfl
  intro t _
  rw [factor, map_zsmul, schemePullbackClass_of_bundle, signedCoordinateIndex_apply]

theorem signedProjectiveTwist_isInvertible (k m : ℕ) (A B : ℤ) (i : Fin (k+m+1)) :
    Stacks.SheafOfModules.IsInvertible (coefficientProjectiveLine K).left.presheaf
      (coefficientProjectiveLine K).left.ringCatIsSheaf (signedProjectiveTwist K k m A B i) :=
  StacksProjectiveTwist.isInvertible_twistingSheaf K 1 _

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_projectiveTwist (f : E ⟶ coefficientProjectiveLine K)
    (L : E.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible E.left.presheaf E.left.ringCatIsSheaf L)
    (hOne : pullbackPicardClass f.left (twistingSheaf (coefficientLineGrading K) 1)
      (StacksProjectiveTwist.isInvertible_twistingSheaf K 1 1) =
        (2 : ℤ) • picardClass E.left.presheaf E.left.ringCatIsSheaf L hL) (d : ℤ) :
    pullbackPicardClass f.left (twistingSheaf (coefficientLineGrading K) d)
      (StacksProjectiveTwist.isInvertible_twistingSheaf K 1 d) =
        (2 * d) • picardClass E.left.presheaf E.left.ringCatIsSheaf L hL := by
  let twists := StacksProjectiveTwist.twistPicardHom K 1
  have hd : twists d = d • twists 1 := by
    simpa only [zsmul_eq_mul, mul_one, Int.cast_id] using (map_zsmul twists d (1 : ℤ))
  rw [← schemePullbackClass_of_bundle]
  change Stacks.Picard.schemePullbackClassHom f.left (twists d) = _
  rw [hd, map_zsmul]
  have h := (schemePullbackClass_of_bundle f.left (twistingSheaf (coefficientLineGrading K) 1)
    (StacksProjectiveTwist.isInvertible_twistingSheaf K 1 1)).trans hOne
  change Stacks.Picard.schemePullbackClassHom f.left (twists 1) = _ at h
  rw [h, smul_smul, mul_comm d 2]

set_option backward.isDefEq.respectTransparency false in
/-- The class of the actual pulled-back exterior product of projective twists is the
ambient class for the Cartier filtration. The only class input is `x*O(1) = 2[O(0_E)]`. -/
theorem signedCoordinateClass_of_projectiveTwists {k m : ℕ} (f : E ⟶ coefficientProjectiveLine K)
    (A B : ℤ) (L : E.left.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible E.left.presheaf E.left.ringCatIsSheaf L)
    (hOne : pullbackPicardClass f.left (twistingSheaf (coefficientLineGrading K) 1)
      (StacksProjectiveTwist.isInvertible_twistingSheaf K 1 1) =
        (2 : ℤ) • picardClass E.left.presheaf E.left.ringCatIsSheaf L hL) :
    let P := coefficientProjectiveLine K
    let F := signedProjectiveTwist K k m A B
    let hF := signedProjectiveTwist_isInvertible (K := K) k m A B
    let g := (CategoryTheory.Limits.Pi.map (fun _ : Fin (k+m+1) => f) ≫ (powerIsoFold P (k+m+1)).hom).left
    pullbackPicardClass g (foldBox P F) (isInvertible_foldBox P (k+m+1) F hF) =
      signedCoordinateClass (k := k) (m := m) E A B L hL := by
  dsimp only
  refine signedCoordinateClass_of_powerFold_pullback E f A B L hL (signedProjectiveTwist K k m A B)
    (signedProjectiveTwist_isInvertible k m A B) ?_
  intro t
  change pullbackPicardClass f.left (twistingSheaf (coefficientLineGrading K)
    (signedProjectiveDegree k m A B (signedCoordinateIndex k m t)))
    (StacksProjectiveTwist.isInvertible_twistingSheaf K 1 _) = _
  rw [pullback_projectiveTwist E f L hL hOne, signedProjectiveDegree,
    Equiv.symm_apply_apply]
  congr 1
  rcases t with _ | (i | j) <;> simp [signedComponentCoordinateWeights, mul_neg]

end SemaevGeometry.StacksFibreVanishing

#print axioms SemaevGeometry.StacksFibreVanishing.signedCoordinateClass_of_powerFold_pullback
#print axioms SemaevGeometry.StacksFibreVanishing.signedCoordinateClass_of_projectiveTwists
