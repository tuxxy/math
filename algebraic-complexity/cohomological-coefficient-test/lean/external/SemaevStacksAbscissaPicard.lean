module

public import SemaevStacksAbscissaTwistIso
public import SemaevStacksWeierstrassOrigin
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Pullback

/-! The abscissa pullback of the projective twist has twice the origin class. -/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.SheafOfModules (pullbackPicardClass)
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K]

local notation "𝒢" => MvPolynomial.homogeneousSubmodule (Fin 2) K
local notation "𝒫" => AlgebraicGeometry.Proj 𝒢
local notation "L₁" => twistingSheafModule 𝒢 1

set_option backward.isDefEq.respectTransparency false in
/-- The class of the pulled-back projective twist is twice the origin class. -/
theorem abscissa_pullbackPicardClass_twistingSheaf_one (a b : K)
    (hL : Stacks.SheafOfModules.IsInvertible (𝒫).presheaf (𝒫).ringCatIsSheaf L₁) :
    let := gluedCurveStructure_isProper a b
    let := originIdeal_isEffectiveCartier a b
    pullbackPicardClass (abscissaToProjectiveLine a b) L₁ hL =
      (2 : ℤ) • Stacks.Divisors.picardClass (originIdeal a b) := by
  let : IsProper (gluedCurveStructure a b) := gluedCurveStructure_isProper a b
  let X := gluedCurve a b
  let f := abscissaToProjectiveLine a b
  let O := originIdeal a b
  let : Stacks.Divisors.IsEffectiveCartierDivisor O := originIdeal_isEffectiveCartier a b
  let M : X.Modules := (Scheme.Modules.pullback f).obj L₁
  let hM : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M := by
    let := hL
    exact Stacks.RingedSpace.modulePullback_isInvertible f.toLRSHom.toShHom L₁
  let e : M ≅ Stacks.Divisors.invertibleSheaf' (O ^ 2) :=
    abscissa_pullback_twistingSheaf_one_iso a b
  have hp := (Stacks.SheafOfModules.picardClass_eq_iff _ _ M _ hM
    (Stacks.Divisors.isInvertible_invertibleSheaf_picard (O ^ 2))).mpr ⟨e⟩
  change pullbackPicardClass f L₁ hL = _
  rw [Stacks.SheafOfModules.pullbackPicardClass_eq_picardClass f L₁ hL hM]
  exact hp.trans (Stacks.Divisors.picardClass_pow O 2)

set_option backward.isDefEq.respectTransparency false in
/-- The class identity as used by signed-fibre vanishing, stated with the
kernel of the actual group identity. -/
theorem weierstrass_abscissa_pullbackPicardClass_twistingSheaf_one [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    (hL : Stacks.SheafOfModules.IsInvertible (𝒫).presheaf (𝒫).ringCatIsSheaf L₁) :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    letI := weierstrassAbelian_one_isEffectiveCartier W short₁ short₂ short₃
    pullbackPicardClass (abscissaProjectiveOver W.a₄ W.a₆).left L₁ hL =
      (2 : ℤ) • Stacks.Divisors.picardClass
        (1 : 𝟙_ (Over (Spec (.of K))) ⟶ curveOverBase W.a₄ W.a₆).left.ker := by
  let := weierstrassAbelianGrpObj W short₁ short₂ short₃
  let hIdentity := weierstrassAbelian_one_isEffectiveCartier W short₁ short₂ short₃
  let := gluedCurveStructure_isProper W.a₄ W.a₆
  let hCartier := originIdeal_isEffectiveCartier W.a₄ W.a₆
  have hOrigin : originIdeal W.a₄ W.a₆ =
      (1 : 𝟙_ (Over (Spec (.of K))) ⟶ curveOverBase W.a₄ W.a₆).left.ker :=
    congrArg Scheme.Hom.ker (weierstrassAbelian_one_left W short₁ short₂ short₃).symm
  have hPicard := @Stacks.Divisors.picardClass_congr (gluedCurve W.a₄ W.a₆) _ _
    hOrigin hCartier hIdentity
  exact (abscissa_pullbackPicardClass_twistingSheaf_one W.a₄ W.a₆ hL).trans
    (congrArg ((2 : ℤ) • ·) hPicard)

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.abscissa_pullbackPicardClass_twistingSheaf_one
#print axioms SemaevGeometry.Abscissa.weierstrass_abscissa_pullbackPicardClass_twistingSheaf_one
