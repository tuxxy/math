module

public import StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Basic
public import StacksFrontier.AlgebraicGeometry.CurveTensorEulerUnit.IntegralDevissage
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Pullback
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare

/-! Degree on the Picard group of a proper integral curve. -/

public noncomputable section

namespace SemaevGeometry.StacksFibreVanishing

open AlgebraicGeometry CategoryTheory
open Stacks.SheafOfModules (picardClass schemeTensor isInvertible_schemeTensor)

universe u

variable (K : Type u) [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable [IsProper f] [IsCurve K f] (hdim : topologicalKrullDim X ≤ 1)

set_option backward.isDefEq.respectTransparency false in
/-- Degree additivity on a proper curve follows from coherent dévissage and finite cohomology. -/
private theorem curveDegree_schemeTensor_eq_add (M N : X.Modules)
    (hM : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M)
    (hN : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf N) :
    @invertibleCurveDegree K _ X f _ hdim (schemeTensor X M N)
      (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
        (isInvertible_schemeTensor X M N hM hN)) =
      @invertibleCurveDegree K _ X f _ hdim M
        (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hM) +
      @invertibleCurveDegree K _ X f _ hdim N
        (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hN) := by
  let _ : IsNoetherian X := Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field K f
  exact invertibleCurveDegree_tensorSheaf_eq_add_of_devissage K f
    (Stacks.AlgebraicGeometry.CoherentDevissage.property_of_isCoherent_of_isIntegral X)
    (fun G _ _ _ _ hG => forall_finiteDimensional_cohomologyOverField_of_isProper K f G hG)
    (forall_finiteDimensional_cohomologyOverField_of_isProper K f _
      (Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X))
    hdim M N
    (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hM)
    (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hN)
    (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
      (isInvertible_schemeTensor X M N hM hN))

/-- Compute the degree by any representative of the Picard class. -/
@[expose]
def curvePicardDegreeOfClass (a : Stacks.Picard.ofScheme X) : ℤ :=
  let rep := Stacks.Picard.picardRepresentative X.toRingedSpace a
  @invertibleCurveDegree K _ X f _ hdim rep.obj
    (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ rep.property)

set_option backward.isDefEq.respectTransparency false in
omit [IsCurve K f] in
private theorem degreeOfClass_picardClass (L : X.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L) :
    curvePicardDegreeOfClass K f hdim (picardClass X.presheaf X.ringCatIsSheaf L hL) =
      @invertibleCurveDegree K _ X f _ hdim L
        (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL) := by
  let a := picardClass X.presheaf X.ringCatIsSheaf L hL
  let rep := Stacks.Picard.picardRepresentative X.toRingedSpace a
  have eq : picardClass X.presheaf X.ringCatIsSheaf rep.obj rep.property = a :=
    Stacks.Picard.classOf_picardRepresentative X.toRingedSpace a
  obtain ⟨i⟩ := ((Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ rep.property hL).mp eq)
  exact @invertibleCurveDegree_eq_of_iso K _ X f _ hdim rep.obj L
    (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ rep.property)
    (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL) i

set_option backward.isDefEq.respectTransparency false in
/-- The degree homomorphism from the Picard group to the integers. -/
def curvePicardDegree : Stacks.Picard.ofScheme X →+ ℤ :=
  AddMonoidHom.mk' (curvePicardDegreeOfClass K f hdim) fun a b => by
    let M := Stacks.Picard.picardRepresentative X.toRingedSpace a
    let N := Stacks.Picard.picardRepresentative X.toRingedSpace b
    let cM := picardClass X.presheaf X.ringCatIsSheaf M.obj M.property
    let cN := picardClass X.presheaf X.ringCatIsSheaf N.obj N.property
    have eqM : cM = a := Stacks.Picard.classOf_picardRepresentative X.toRingedSpace a
    have eqN : cN = b := Stacks.Picard.classOf_picardRepresentative X.toRingedSpace b
    let hMN := isInvertible_schemeTensor X M.obj N.obj M.property N.property
    have eqSum : picardClass X.presheaf X.ringCatIsSheaf (schemeTensor X M.obj N.obj) hMN = a + b :=
      (Stacks.SheafOfModules.picardClass_schemeTensor X M.obj N.obj M.property N.property).trans
        (congrArg₂ (· + ·) eqM eqN)
    calc
      _ = curvePicardDegreeOfClass K f hdim
          (picardClass X.presheaf X.ringCatIsSheaf (schemeTensor X M.obj N.obj) hMN) :=
        congrArg (curvePicardDegreeOfClass K f hdim) eqSum.symm
      _ = @invertibleCurveDegree K _ X f _ hdim (schemeTensor X M.obj N.obj)
          (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hMN) :=
        degreeOfClass_picardClass K f hdim _ hMN
      _ = _ := curveDegree_schemeTensor_eq_add K f hdim M.obj N.obj M.property N.property

theorem curvePicardDegree_picardClass (L : X.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L) :
    curvePicardDegree K f hdim (picardClass X.presheaf X.ringCatIsSheaf L hL) =
      @invertibleCurveDegree K _ X f _ hdim L
        (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL) :=
  degreeOfClass_picardClass K f hdim L hL

theorem curvePicardDegree_apply (a : Stacks.Picard.ofScheme X) :
    curvePicardDegree K f hdim a = curvePicardDegreeOfClass K f hdim a := by
  unfold curvePicardDegree AddMonoidHom.mk'
  rfl

end SemaevGeometry.StacksFibreVanishing

#print axioms SemaevGeometry.StacksFibreVanishing.curvePicardDegree
#print axioms SemaevGeometry.StacksFibreVanishing.curvePicardDegree_picardClass
