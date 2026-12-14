module

public import SemaevStacksCurveSectionDegree
public import SemaevStacksWeierstrassOrigin
public import StacksFrontier.AlgebraicGeometry.Divisors.CanonicalSectionZeroScheme
public import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic
public import StacksFrontier.AlgebraicGeometry.LiftInvertible.Basic
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper

/-! The actual Cartier divisor of the abelian-curve origin has degree one. -/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory Opposite RingedSpaceModuleAdjunction TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor invertibleSheaf' invertibleSheaf_isInvertible)
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

variable {K : Type u} [Field K]

set_option backward.isDefEq.respectTransparency false in
private theorem finrank_cohomology_zero_of_fieldPoint {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of K)) [IsIso f] (L : Z.Modules)
    [Stacks.SheafOfModules.IsInvertible Z.presheaf (structureSheafRing Z.toRingedSpace).property L] :
    Module.finrank K (cohomologyOverField K f L 0) = 1 := by
  have : Subsingleton (Z : Type u) := (Scheme.homeoOfIso (asIso f)).injective.subsingleton
  obtain ⟨e⟩ := Stacks.SheafOfModules.nonempty_iso_unit_of_discreteTopology Z L
  have : IsIso f.appTop := by
    rw [← Scheme.Γ_map_op]
    exact Functor.map_isIso Scheme.Γ f.op
  let g := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop
  let : Algebra K Γ(Z, ⊤) := g.hom.toAlgebra
  have bijective : Function.Bijective (algebraMap K Γ(Z, ⊤)) := ConcreteCategory.bijective_of_isIso g
  calc
    _ = Module.finrank K (cohomologyOverField K f (SheafOfModules.unit Z.ringCatSheaf) 0) :=
      finrank_cohomologyOverField_eq_of_iso K f e 0
    _ = Module.finrank K Γ(Z, ⊤) := finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections K f
    _ = 1 := Module.finrank_of_bijective_algebraMap bijective

variable [IsAlgClosed K] [DecidableEq K]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The degree-one divisor in the class computations is the concrete group origin. -/
theorem weierstrassAbelian_origin_degree_one
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (dim : topologicalKrullDim (curveOverBase W.a₄ W.a₆).left ≤ 1) :
    letI := weierstrassAbelianGrpObj W h₁ h₂ h₃
    let E := curveOverBase W.a₄ W.a₆
    let _ : IsProper E.hom := gluedCurveStructure_isProper W.a₄ W.a₆
    let o : (𝟙_ (Over (Spec (.of K)))) ⟶ E := 1
    let _ := weierstrassAbelian_one_isEffectiveCartier W h₁ h₂ h₃
    @invertibleCurveDegree K _ E.left E.hom _ dim (invertibleSheaf' o.left.ker)
      (invertibleSheaf_isInvertible o.left.ker) = 1 := by
  let := weierstrassAbelianGrpObj W h₁ h₂ h₃
  let E := curveOverBase W.a₄ W.a₆
  let o : (𝟙_ (Over (Spec (.of K)))) ⟶ E := 1
  let X := E.left
  let f := E.hom
  let _ : IsProper (gluedCurveStructure W.a₄ W.a₆) := gluedCurveStructure_isProper W.a₄ W.a₆
  let _ : IsProper f := gluedCurveStructure_isProper W.a₄ W.a₆
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let _ : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property U :=
    Stacks.SheafOfModules.isInvertible_unit _ _
  have finite := forall_finiteDimensional_cohomologyOverField_of_isProper K f U
    (Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X U)
  let D : X.IdealSheafData := originIdeal W.a₄ W.a₆
  let _ : IsEffectiveCartierDivisor D := originIdeal_isEffectiveCartier W.a₄ W.a₆
  let L := Stacks.Divisors.divisorSheaf D
  let s := Stacks.Divisors.canonicalSection' D
  let I := zeroScheme X L (s.eval (op ⊤))
  let j := I.subschemeι
  let M := (Scheme.Modules.pullback j).obj L
  have hI : I = D := Stacks.Divisors.zeroScheme_canonicalSection D
  have effective : IsEffectiveCartierDivisor I := hI.symm ▸ originIdeal_isEffectiveCartier W.a₄ W.a₆
  let _ : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    Stacks.Divisors.isInvertible_divisorSheaf D
  have regular : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L s).mp effective
  have : IsIso (j ≫ f) := by
    change IsIso (I.subschemeι ≫ f)
    rw [hI]
    exact originIdeal_structure_isIso W.a₄ W.a₆
  let _ : Stacks.SheafOfModules.IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L :=
    Stacks.Divisors.isTensorInvertible_invertibleSheaf D
  let _ : Stacks.SheafOfModules.IsInvertible I.subscheme.presheaf
      (structureSheafRing I.subscheme.toRingedSpace).property M :=
    Stacks.RingedSpace.modulePullback_isInvertible j.toLRSHom.toShHom L
  have h := (SemaevGeometry.StacksFibreVanishing.degree_eq_finrank_zeroScheme f dim L s regular finite).trans
    (congrArg (fun n : ℕ => (n : ℤ)) (finrank_cohomology_zero_of_fieldPoint (j ≫ f) M))
  have eq : o.left.ker = D :=
    congrArg Scheme.Hom.ker (weierstrassAbelian_one_left W h₁ h₂ h₃)
  have same (I J : X.IdealSheafData) (e : I = J)
      [IsEffectiveCartierDivisor I] [IsEffectiveCartierDivisor J] :
      @invertibleCurveDegree K _ X f _ dim (invertibleSheaf' I) (invertibleSheaf_isInvertible I) =
        @invertibleCurveDegree K _ X f _ dim (invertibleSheaf' J) (invertibleSheaf_isInvertible J) := by
    subst J
    rfl
  let _ : IsEffectiveCartierDivisor o.left.ker := weierstrassAbelian_one_isEffectiveCartier W h₁ h₂ h₃
  exact (same o.left.ker D eq).trans h

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.weierstrassAbelian_origin_degree_one
