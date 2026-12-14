module

public import SemaevStacksSignedComponent
public import SemaevStacksProductVanishing
public import SemaevStacksMatrixTrace
public import SemaevStacksCohomologyIsoPullback

/-!
# Cohomology of a signed-sum component

After diagonalizing the normalized component class, cohomology below the
number of angular variables vanishes by Künneth. Trace along determinant
multiplication transfers that vanishing back to the original component.
-/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksFibreVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open SemaevGeometry.SchemeFibre SemaevGeometry.StacksPicardDiagonal SemaevGeometry.StacksProduct
open RingedSpaceModuleAdjunction Stacks.Morphisms
open Stacks.SheafOfModules (picardClass pullbackPicardClass)
open scoped CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K]


set_option backward.isDefEq.respectTransparency false in
/-- The cohomology of a signed-component coefficient sheaf vanishes below `k`, once its class
has been identified with the coordinate and preceding-divisor expression. -/
theorem isZero_Hgroup_signedComponent_below {p k m : ℕ} [Fact p.Prime] [CharP K p]
    (E : Over (Spec (CommRingCat.of K))) [GrpObj E] [IsCommMonObj E] [IsAbelianVariety K E] [IsCurve K E.hom]
    (cube : Stacks.Groupoids.HasTheoremOfTheCube E)
    (two : (2 : ZMod p) ≠ 0)
    (rank : ∀ d : ℤ, (d : K) ≠ 0 → ∃ e : ℕ,
      IsFiniteLocallyFreeOfRank ((𝟙 E : E ⟶ E) ^ d).left e ∧ (e : K) ≠ 0)
    (L : E.left.Modules) (hL : Stacks.SheafOfModules.IsInvertible E.left.presheaf E.left.ringCatIsSheaf L)
    (symmetric : (modulePullback (ι : E ⟶ E).left.toLRSHom.toShHom).obj L ≅ L)
    (dim : topologicalKrullDim E.left ≤ 1) (degreeOne : @invertibleCurveDegree K _ E.left E.hom _ dim L
        (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL) = 1)
    (A B : ℤ) (hB : 0 ≤ B) (inequality : (k : ℤ)*B < ((m : ℤ)+1)*A)
    {J : Type*} [Fintype J] [DecidableEq J] (multiplicity : J → ℤ) (nonnegative : ∀ j, 0 ≤ multiplicity j)
    (signs : Fin (k+m+1) → Bool) (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E)
    (previous : J → Fin (k+m+1) → Bool) (previousTarget : J → ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E))
    (F : (signedSumFibre E signs target).left.Modules)
    (hF : Stacks.SheafOfModules.IsInvertible (signedSumFibre E signs target).left.presheaf
      (signedSumFibre E signs target).left.ringCatIsSheaf F)
    (classEq : picardClass (signedSumFibre E signs target).left.presheaf
        (signedSumFibre E signs target).left.ringCatIsSheaf F hF =
      signedComponentClass E L hL A B multiplicity signs target previous previousTarget)
    {q : ℕ} (below : q < k) :
    IsZero (Hgroup (signedSumFibre E signs target).left.ringCatSheaf ⊤ q F) := by
  obtain ⟨P, classes, det, count, split⟩ := signedComponentClass_externalFactors E L hL cube two A B hB
    inequality multiplicity nonnegative signs target previous previousTarget symmetric dim degreeOne
  let norm := normalizedSignedFibreIso E signs target
  let normF := (Scheme.Modules.pullback norm.hom.left).obj F
  let normInv := isInvertible_pullback norm.hom.left F hF
  let f := matrixMorphism E P
  let pulledF := (Scheme.Modules.pullback f.left).obj normF
  let pulledInv := isInvertible_pullback f.left normF normInv
  have separated : IsSeparated (power E (k+m)).hom := power_property E @IsSeparated inferInstance (k+m)
  have splitBundle : picardClass (power E (k+m)).left.presheaf
        (power E (k+m)).left.ringCatIsSheaf pulledF pulledInv =
      ∑ i, Stacks.Picard.schemePullbackClassHom (Pi.π (fun _ : Fin (k+m) => E) i).left (classes i) := by
    have normalizedClass := (picardClass_pullback norm.hom.left F hF).trans
      (congrArg (Stacks.Picard.schemePullbackClassHom norm.hom.left) classEq)
    exact (picardClass_pullback f.left normF normInv).trans
      ((congrArg (Stacks.Picard.schemePullbackClassHom f.left) normalizedClass).trans split)
  obtain ⟨eBundle⟩ := nonempty_iso_pullback_foldBox_of_class_eq E (k+m) pulledF pulledInv classes splitBundle
  let boxes (i : Fin (k+m)) := (Stacks.Picard.picardRepresentative E.left.toRingedSpace (classes i)).obj
  let boxInv (i : Fin (k+m)) := (Stacks.Picard.picardRepresentative E.left.toRingedSpace (classes i)).property
  let neg (i : Fin (k+m)) := curvePicardDegree K E.hom dim (classes i) < 0
  let _ : DecidablePred neg := fun _ => inferInstance
  have boxH0 (i : Fin (k+m)) (hi : neg i) : IsZero (cohomologyOverField K E.hom (boxes i) 0) := by
    let := boxInv i
    apply isZero_cohomologyOverField_zero_of_negativeDegree E.hom dim
    simpa only [neg, curvePicardDegree_apply, curvePicardDegreeOfClass, boxes] using hi
  have boxVanishing : IsZero (cohomologyOverField K (foldProduct E (k+m)).hom (foldBox E boxes) q) :=
    isZero_cohomologyOverField_foldBox_below E boxes boxInv neg boxH0 (below.trans_le count)
  let comparison := powerIsoFold E (k+m)
  have folded : IsZero (Hgroup (foldProduct E (k+m)).left.ringCatSheaf ⊤ q (foldBox E boxes)) :=
    (isZero_cohomologyOverField_iff_isZero_hgroup K _ _ _).mp boxVanishing
  let _ : (foldBox E boxes).IsQuasicoherent := quasicoherent_of_invertible _
    (isInvertible_foldBox E (k+m) boxes boxInv)
  have foldedPull : IsZero (Hgroup (power E (k+m)).left.ringCatSheaf ⊤ q
      ((Scheme.Modules.pullback comparison.hom.left).obj (foldBox E boxes))) :=
    (isZero_Hgroup_pullback_iso_iff comparison.hom.left _ q).mpr folded
  have above : IsZero (Hgroup (power E (k+m)).left.ringCatSheaf ⊤ q pulledF) :=
    foldedPull.of_iso ((Hfunctor (power E (k+m)).left.ringCatSheaf ⊤ q).mapIso eBundle)
  have detField : (P.det : K) ≠ 0 := fun h => det
    ((CharP.intCast_eq_zero_iff (ZMod p) p P.det).mpr ((CharP.intCast_eq_zero_iff K p P.det).mp h))
  obtain ⟨e, he, nonzero⟩ := rank P.det detField
  let _ : Stacks.Ample.IsInvertibleModule (power E (k+m)).left normF :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp normInv
  have belowNorm : IsZero (Hgroup (power E (k+m)).left.ringCatSheaf ⊤ q normF) :=
    isZero_Hgroup_of_matrix_pullback E P e he nonzero normF q above
  let _ : F.IsQuasicoherent := quasicoherent_of_invertible F hF
  exact (isZero_Hgroup_pullback_iso_iff norm.hom.left F q).mp belowNorm

end SemaevGeometry.StacksFibreVanishing

#print axioms SemaevGeometry.StacksFibreVanishing.isZero_Hgroup_signedComponent_below
