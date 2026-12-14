module

public import SemaevPolarization
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowPullback
public import StacksFrontier.AlgebraicGeometry.PicardUFD.Affine

/-!
# Picard classes of affine signed sums

Apply the actual theorem of the cube to pullbacks of a symmetric line bundle
on an elliptic curve. The domain can be any scheme over the same field.
-/

public noncomputable section

namespace SemaevGeometry.StacksPicardDiagonal

open AlgebraicGeometry CategoryTheory MonoidalCategory
open RingedSpaceModuleAdjunction
open Stacks.SheafOfModules (PicardGroup pullbackPicardClass pullbackPicardClass_comp
  pullbackPicardClass_congr pullbackPicardClass_eq_zero_iff)
open scoped CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K]
variable (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A]
variable (L : A.left.Modules)
variable (hL : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)

abbrev SchemePic (X : Scheme.{u}) := PicardGroup X.presheaf X.ringCatIsSheaf

/-- Pulling back a fixed coefficient line bundle defines a Picard-valued function on the
additive group of maps to the abelian variety. -/
@[expose] def pullbackClass {T : Over (Spec (CommRingCat.of K))}
    (p : Additive (T ⟶ A)) : SchemePic T.left :=
  pullbackPicardClass p.toMul.left L hL

omit [GrpObj A] [IsCommMonObj A] in
/-- Evaluate the Picard-valued function on a given map to the abelian variety. -/
theorem pullbackClass_apply {T : Over (Spec (CommRingCat.of K))}
    (p : Additive (T ⟶ A)) :
    pullbackClass A L hL p = pullbackPicardClass p.toMul.left L hL := rfl

/-- The actual Picard-class pullback satisfies the stock cube identity. -/
theorem pullbackClass_cube [IsAbelianVariety K A] {T : Over (Spec (CommRingCat.of K))}
    (cube : Stacks.Groupoids.HasTheoremOfTheCube A) :
    PullbackCube (pullbackClass A L hL (T := T)) := by
  intro x y z
  exact Stacks.Groupoids.pullbackPicardClass_cubeRelation A cube L hL x.toMul y.toMul z.toMul

/-- An inversion-invariant coefficient bundle makes the Picard-valued function symmetric. -/
theorem pullbackClass_symmetric {T : Over (Spec (CommRingCat.of K))}
    (e : ((modulePullback (ι : A ⟶ A).left.toLRSHom.toShHom).obj L) ≅ L)
    (p : Additive (T ⟶ A)) : pullbackClass A L hL (-p) = pullbackClass A L hL p := by
  let f := p.toMul
  have comp : (-p).toMul = f ≫ (ι : A ⟶ A) := by
    change f⁻¹ = f ≫ _
    rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id]
  have hL' : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf
      ((modulePullback (ι : A ⟶ A).left.toLRSHom.toShHom).obj L) := by
    let _ := hL
    exact Stacks.RingedSpace.modulePullback_isInvertible _ L
  change pullbackPicardClass (-p).toMul.left L hL = pullbackPicardClass f.left L hL
  rw [comp, Over.comp_left, pullbackPicardClass_comp _ _ _ _ hL']
  exact pullbackPicardClass_congr _ _ _ hL' hL e

omit [GrpObj A] [IsCommMonObj A] in
/-- Constant maps have zero pullback class because line bundles on the base point are trivial. -/
theorem pullbackClass_constant (T : Over (Spec (CommRingCat.of K)))
    (point : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) :
    pullbackClass A L hL (Additive.ofMul ((Over.homMk T.hom (by simp)) ≫ point)) = 0 := by
  let f := point.left
  have hL' : Stacks.SheafOfModules.IsInvertible (Spec (CommRingCat.of K)).presheaf
      (Spec (CommRingCat.of K)).ringCatIsSheaf ((modulePullback f.toLRSHom.toShHom).obj L) := by
    let _ := hL
    exact Stacks.RingedSpace.modulePullback_isInvertible _ L
  obtain ⟨e⟩ := Stacks.PicardUFD.isTrivial_of_isInvertible_spec K
    ((modulePullback f.toLRSHom.toShHom).obj L)
  change pullbackPicardClass (T.hom ≫ f) L hL = 0
  apply (pullbackPicardClass_eq_zero_iff _ _ _).mpr
  exact ⟨(modulePullbackComp T.hom.toLRSHom.toShHom f.toLRSHom.toShHom).app L ≪≫
    (modulePullback T.hom.toLRSHom.toShHom).mapIso e ≪≫
    modulePullbackObjUnitIso T.hom.toLRSHom.toShHom⟩

/-- The two triangular exponents in the cube formula add to the square. -/
private theorem triangular_add_neg (n : ℤ) :
    Stacks.Groupoids.triangularNumber n + Stacks.Groupoids.triangularNumber (-n) = n ^ 2 := by
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  rw [mul_add, Stacks.Groupoids.two_mul_triangularNumber, Stacks.Groupoids.two_mul_triangularNumber]
  ring

omit [IsCommMonObj A] in
/-- Pullback of an inversion-invariant line bundle by multiplication by `n`
multiplies its Picard class by `n²`. -/
theorem zpow_pullbackPicardClass_sq [IsAbelianVariety K A]
    (cube : Stacks.Groupoids.HasTheoremOfTheCube A)
    (e : ((modulePullback (ι : A ⟶ A).left.toLRSHom.toShHom).obj L) ≅ L)
    (n : ℤ) :
    pullbackPicardClass ((𝟙 A : A ⟶ A) ^ n).left L hL =
      n^2 • Stacks.SheafOfModules.picardClass A.left.presheaf A.left.ringCatIsSheaf L hL := by
  have symmetry : pullbackPicardClass (ι : A ⟶ A).left L hL =
      Stacks.SheafOfModules.picardClass A.left.presheaf A.left.ringCatIsSheaf L hL :=
    (Stacks.SheafOfModules.picardClass_eq_iff A.left.presheaf A.left.ringCatIsSheaf
      _ _ _ hL).mpr ⟨e⟩
  let P := Stacks.SheafOfModules.picardClass A.left.presheaf A.left.ringCatIsSheaf L hL
  calc
    _ = Stacks.Groupoids.triangularNumber n • P +
        Stacks.Groupoids.triangularNumber (-n) • pullbackPicardClass (ι : A ⟶ A).left L hL :=
      Stacks.Groupoids.zpowIdPicardClass_eq A L hL cube n
    _ = Stacks.Groupoids.triangularNumber n • P + Stacks.Groupoids.triangularNumber (-n) • P :=
      congrArg (fun C => Stacks.Groupoids.triangularNumber n • P +
        Stacks.Groupoids.triangularNumber (-n) • C) symmetry
    _ = (Stacks.Groupoids.triangularNumber n + Stacks.Groupoids.triangularNumber (-n)) • P :=
      (add_zsmul P _ _).symm
    _ = n ^ 2 • P := congrArg (fun a : ℤ => a • P) (triangular_add_neg n)

omit [IsCommMonObj A] in
/-- Multiplication by `n` pulls a symmetric line bundle back to its `n²`-th tensor power. -/
theorem zpow_pullback_iso_sq [IsAbelianVariety K A]
    (cube : Stacks.Groupoids.HasTheoremOfTheCube A)
    (e : ((modulePullback (ι : A ⟶ A).left.toLRSHom.toShHom).obj L) ≅ L)
    (n : ℤ) :
    Nonempty (((modulePullback ((𝟙 A : A ⟶ A) ^ n).left.toLRSHom.toShHom).obj L) ≅
      Stacks.SheafOfModules.schemeTensorPower A.left L hL (n ^ 2)) := by
  let f := ((𝟙 A : A ⟶ A) ^ n).left
  have hpull : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf
      ((modulePullback f.toLRSHom.toShHom).obj L) := by
    let _ := hL
    exact Stacks.RingedSpace.modulePullback_isInvertible _ L
  let hpow := Stacks.SheafOfModules.isInvertible_schemeTensorPower A.left L hL (n ^ 2)
  apply (Stacks.SheafOfModules.picardClass_eq_iff A.left.presheaf A.left.ringCatIsSheaf
    _ _ hpull hpow).mp
  rw [← Stacks.SheafOfModules.pullbackPicardClass_eq_picardClass f L hL hpull,
    zpow_pullbackPicardClass_sq A L hL cube e n,
    Stacks.SheafOfModules.picardClass_schemeTensorPower A.left L hL (n ^ 2)]

end SemaevGeometry.StacksPicardDiagonal

#print axioms SemaevGeometry.StacksPicardDiagonal.pullbackClass_cube
#print axioms SemaevGeometry.StacksPicardDiagonal.pullbackClass_symmetric
#print axioms SemaevGeometry.StacksPicardDiagonal.pullbackClass_constant

#print axioms SemaevGeometry.StacksPicardDiagonal.zpow_pullback_iso_sq
