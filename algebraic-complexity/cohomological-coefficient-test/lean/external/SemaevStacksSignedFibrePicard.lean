module

public import SemaevStacksProductPicard
public import SemaevStacksSignedFibreIdeal
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass

/-! Picard classes of the signed Cartier fibres and symmetry of the origin bundle. -/

public noncomputable section

namespace SemaevGeometry.StacksPicardDiagonal

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction
open SemaevGeometry.SchemeFibre
open Stacks.SheafOfModules (picardClass pullbackPicardClass)
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

variable {K : Type u} [Field K]
variable (E : Over (Spec (CommRingCat.of K))) [GrpObj E] [IsCommMonObj E]

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_negativeTwist_class_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    (D : Y.IdealSheafData) (C : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    [Stacks.Divisors.IsEffectiveCartierDivisor C]
    (e : (Scheme.Modules.pullback f).obj (Stacks.Divisors.negativeTwist' D) ≅
      Stacks.Divisors.negativeTwist' C) :
    Stacks.Picard.schemePullbackClassHom f (Stacks.Divisors.negativeTwistPicardClass D) =
      Stacks.Divisors.negativeTwistPicardClass C := by
  let L : Y.Modules := Stacks.Divisors.negativeTwist' D
  let N : X.Modules := Stacks.Divisors.negativeTwist' C
  let hL := Stacks.Divisors.isInvertible_negativeTwist_picard D
  let hN := Stacks.Divisors.isInvertible_negativeTwist_picard C
  let invPull := isInvertible_pullback f L hL
  have represented : picardClass X.presheaf X.ringCatIsSheaf ((Scheme.Modules.pullback f).obj L) invPull =
      picardClass X.presheaf X.ringCatIsSheaf N hN :=
    (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ invPull hN).mpr ⟨e⟩
  exact (picardClass_pullback f L hL).symm.trans represented

set_option backward.isDefEq.respectTransparency false in
/-- The class of the negative signed-fibre twist is the negative pullback of the origin class. -/
theorem signedFibreIdeal_negativePicardClass [Flat E.hom] [IsClosedImmersion (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left]
    (origin : Stacks.Divisors.IsEffectiveCartierDivisor (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
    {n : ℕ} (signs : Fin (n+1) → Bool) (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) :
    let _ := origin
    let _ := signedFibreIdeal_isEffectiveCartier E origin signs target
    Stacks.Divisors.negativeTwistPicardClass (signedFibreIdeal E signs target) =
      -pullbackPicardClass (signedSumDifference E signs target).left
        (Stacks.Divisors.invertibleSheaf' (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
        (Stacks.Divisors.isInvertible_invertibleSheaf_picard (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker) := by
  let _ := origin
  let _ := signedFibreIdeal_isEffectiveCartier E origin signs target
  let D := (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker
  let C := signedFibreIdeal E signs target
  let f := (signedSumDifference E signs target).left
  let G := Stacks.Picard.schemePullbackClassHom f
  have equal := pullback_negativeTwist_class_eq f D C (signedFibreIdeal_pullbackIso E origin signs target)
  calc
    _ = G (Stacks.Divisors.negativeTwistPicardClass D) := equal.symm
    _ = G (-Stacks.Divisors.picardClass D) :=
      congrArg G (Stacks.Divisors.negativeTwistPicardClass_eq_neg D)
    _ = -G (Stacks.Divisors.picardClass D) := map_neg G _
    _ = _ := congrArg Neg.neg (schemePullbackClass_of_bundle f (Stacks.Divisors.invertibleSheaf' D)
      (Stacks.Divisors.isInvertible_invertibleSheaf_picard D))

set_option backward.isDefEq.respectTransparency false in
/-- The origin bundle of the elliptic factor is preserved by inversion. -/
def originInvertibleSheaf_symm [IsClosedImmersion (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left]
    (origin : Stacks.Divisors.IsEffectiveCartierDivisor (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker) :
    (modulePullback (ι : E ⟶ E).left.toLRSHom.toShHom).obj
      (Stacks.Divisors.invertibleSheaf' (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker) ≅
      Stacks.Divisors.invertibleSheaf' (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker := by
  let D := (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker
  let f := (ι : E ⟶ E).left
  let _ := origin
  let _ : IsIso f := inferInstanceAs (IsIso ((Over.forget (Spec (.of K))).map (ι : E ⟶ E)))
  have hflat : Flat f := inferInstance
  let e := Stacks.Divisors.pullbackIdealSheafComapIso f D (Stacks.Divisors.isPullbackDefined_of_flat f D origin)
  have iso : (Scheme.Modules.pullback f).obj (Stacks.Divisors.negativeTwist' D) ≅
      Stacks.Divisors.negativeTwist' D :=
    e ≪≫ eqToIso (congrArg (fun I => Stacks.Divisors.negativeTwist' I) (origin_ker_comap_inv E))
  have hneg := pullback_negativeTwist_class_eq f D D iso
  have hpos : Stacks.Picard.schemePullbackClassHom f (Stacks.Divisors.picardClass D) =
      Stacks.Divisors.picardClass D := by
    have hneg' : Stacks.Picard.schemePullbackClassHom f (-Stacks.Divisors.picardClass D) =
        -Stacks.Divisors.picardClass D := by
      simpa only [Stacks.Divisors.negativeTwistPicardClass_eq_neg] using hneg
    exact neg_injective ((map_neg (Stacks.Picard.schemePullbackClassHom f)
      (Stacks.Divisors.picardClass D)).symm.trans hneg')
  let L : E.left.Modules := Stacks.Divisors.invertibleSheaf' D
  let hL := Stacks.Divisors.isInvertible_invertibleSheaf_picard D
  let invPull := isInvertible_pullback f L hL
  exact ((Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ invPull hL).mp
    ((picardClass_pullback f L hL).trans hpos)).some

end SemaevGeometry.StacksPicardDiagonal

#print axioms SemaevGeometry.StacksPicardDiagonal.signedFibreIdeal_negativePicardClass
#print axioms SemaevGeometry.StacksPicardDiagonal.originInvertibleSheaf_symm
