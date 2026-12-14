module

public import SemaevStacksInfinityFibre
public import SemaevStacksInfinitySection
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular
public import StacksFrontier.AlgebraicGeometry.DivisorSum.Basic
public import StacksFrontier.AlgebraicGeometry.QuasiAffineNonvanishing.Basic

/-! The projective abscissa pulls `O(1)` back to the Cartier bundle of twice the origin. -/

public noncomputable section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K]

set_option backward.isDefEq.respectTransparency false in
/-- Pull back the infinity section. Its zero scheme is twice the origin,
so the pulled-back projective twist is the Cartier bundle of that divisor. -/
def abscissa_pullback_twistingSheaf_one_iso (a b : K) :
    (Scheme.Modules.pullback (abscissaToProjectiveLine a b)).obj
      (twistingSheafModule (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1) ≅
        Stacks.Divisors.invertibleSheaf' ((originIdeal a b) ^ 2) := by
  let : IsProper (gluedCurveStructure a b) := gluedCurveStructure_isProper a b
  let X := gluedCurve a b
  let G := MvPolynomial.homogeneousSubmodule (Fin 2) K
  let Y := AlgebraicGeometry.Proj G
  let f := abscissaToProjectiveLine a b
  let O := originIdeal a b
  let L : Y.Modules := twistingSheafModule G 1
  let : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L :=
    algebraicGeometry_isInvertible_twistingSheaf G
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 2) K) 1
  let M : X.Modules := (Scheme.Modules.pullback f).obj L
  let : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    Stacks.Divisors.pullback_isInvertible f L
  let s := Stacks.SheafOfModules.sectionsOfTopOfRingSheaf M
    (pullbackGlobalSections f L (lineInfinitySection K))
  have hPullback : zeroScheme X M (pullbackGlobalSections f L (lineInfinitySection K)) =
      (zeroScheme Y L (lineInfinitySection K)).comap f :=
    Stacks.Divisors.zeroScheme_pullback f L (lineInfinitySection K)
  have hInfinity : zeroScheme Y L (lineInfinitySection K) = (lineInfinityProjectivePoint K).ker :=
    (lineInfinityProjectiveIdeal_eq_zeroScheme K).symm
  have hZero : zeroScheme X M (s.eval (op ⊤)) = O ^ 2 := by
    rw [Stacks.SheafOfModules.sectionsOfTopOfRingSheaf_eval_top, hPullback, hInfinity]
    exact abscissa_comap_projectiveInfinityIdeal a b
  have hSquare : Stacks.Divisors.IsEffectiveCartierDivisor (O ^ 2) :=
    Stacks.Divisors.isEffectiveCartierDivisor_pow (originIdeal_isEffectiveCartier a b) 2
  have hRegular := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X M s).mp
    (hZero.symm ▸ hSquare)
  exact invertibleSheafIsoZeroSchemeOfIsRegularSection M s hRegular ≪≫
    eqToIso (congrArg Stacks.Divisors.invertibleSheaf' hZero)

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.abscissa_pullback_twistingSheaf_one_iso
