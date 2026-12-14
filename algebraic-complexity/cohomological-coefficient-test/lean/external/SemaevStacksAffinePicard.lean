module

public import SemaevIntegralDiagonal
public import SemaevSchemeMatrix
public import SemaevStacksPicardDiagonal
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback

/-!
# Exact Picard separation for affine signed rows on a product

The weighted cube calculation applies to canonical group-scheme maps on the
product. After the diagonalizing matrix is substituted, the Picard class is
an actual sum of pullbacks from the elliptic factors.
-/

public noncomputable section

namespace SemaevGeometry.StacksPicardDiagonal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open RingedSpaceModuleAdjunction SemaevGeometry.SchemeFibre
open Stacks.SheafOfModules (picardClass pullbackPicardClass)
open scoped CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K]

local notation "FieldPoint" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

variable (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A]

/-- The same rational point, regarded as a constant map from any test scheme. -/
def constantMap (T : Over (Spec (CommRingCat.of K))) (p : FieldPoint ⟶ A) : T ⟶ A :=
  Over.homMk T.hom (by simp) ≫ p

omit [GrpObj A] [IsCommMonObj A] in
@[reassoc]
theorem comp_constantMap {U T : Over (Spec (CommRingCat.of K))} (f : U ⟶ T)
    (p : FieldPoint ⟶ A) : f ≫ constantMap A T p = constantMap A U p := by
  unfold constantMap
  rw [← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  exact Over.w f

/-- Translation on the elliptic factor by a rational point. -/
def translate (p : FieldPoint ⟶ A) : A ⟶ A := 𝟙 A * constantMap A A p

omit [IsCommMonObj A] in
@[reassoc]
theorem comp_translate {T : Over (Spec (CommRingCat.of K))} (f : T ⟶ A)
    (p : FieldPoint ⟶ A) : f ≫ translate A p = f * constantMap A T p := by
  rw [translate, MonObj.comp_mul, Category.comp_id, comp_constantMap]

omit [IsCommMonObj A] in
/-- Translation by a rational point is an isomorphism, with inverse translation by its inverse. -/
def translateIso (p : FieldPoint ⟶ A) : A ≅ A where
  hom := translate A p
  inv := translate A p⁻¹
  hom_inv_id := by
    rw [comp_translate]
    unfold translate constantMap
    rw [mul_assoc, ← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one, mul_one]
  inv_hom_id := by
    rw [comp_translate]
    unfold translate constantMap
    rw [mul_assoc, ← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one, mul_one]

theorem isIso_translate_left (p : FieldPoint ⟶ A) : IsIso (translate A p).left := by
  change IsIso ((Over.forget (Spec (.of K))).map (translateIso A p).hom)
  infer_instance

/-- The row map with integer coefficients and a constant rational translate. -/
def affineRow {n : ℕ} (m : Fin n → ℤ) (p : FieldPoint ⟶ A) : power A n ⟶ A :=
  Additive.toMul (∑ i, m i • Additive.ofMul (Pi.π (fun _ : Fin n => A) i)) *
    constantMap A (power A n) p

/-- The affine rows defined through the slice and monoidal product agree. -/
theorem affinePowerRow_eq_affineRow {n : ℕ} (m : Fin n → ℤ) (p : FieldPoint ⟶ A) :
    affinePowerRow A m p = affineRow A m p := by
  unfold affinePowerRow affineRow constantMap
  have h : CartesianMonoidalCategory.toUnit (power A n) =
      Over.homMk (power A n).hom (by simp) := Subsingleton.elim _ _
  rw [h, toMul_add, toMul_ofMul]

/-- Composing an affine row with a matrix map substitutes the usual row-times-matrix coefficients. -/
theorem matrixMorphism_comp_affineRow {Row : Type*} [Fintype Row] {n : ℕ}
    (rows : Matrix Row (Fin n) ℤ) (P : Matrix (Fin n) (Fin n) ℤ) (t : Row)
    (p : FieldPoint ⟶ A) : matrixMorphism A P ≫ affineRow A (rows t) p =
      affineRow A ((rows * P) t) p := by
  rw [affineRow, MonObj.comp_mul, comp_constantMap, affineRow]
  congr 1
  apply Additive.ofMul.injective
  rw [ofMul_toMul]
  let comp : Additive (power A n ⟶ A) →+ Additive (power A n ⟶ A) :=
    ((yonedaGrpObj A).map (matrixMorphism A P).op).hom.toAdditive
  change comp (∑ i, rows t i • Additive.ofMul (Pi.π (fun _ : Fin n => A) i)) = _
  simp only [map_sum, map_zsmul]
  change (∑ i, rows t i • Additive.ofMul
    (matrixMorphism A P ≫ Pi.π (fun _ : Fin n => A) i)) = _
  simp only [matrixMorphism_π, ofMul_toMul, Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Finset.sum_smul]
  exact Finset.sum_comm

/-- Pullback on Picard groups, expressed using a fixed representing bundle. -/
theorem schemePullbackClass_of_bundle {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L) :
    Stacks.Picard.schemePullbackClassHom f (picardClass Y.presheaf Y.ringCatIsSheaf L hL) =
      pullbackPicardClass f L hL :=
  Stacks.Picard.pullbackClass_classOf f.toLRSHom.toShHom L hL

/-- Pullback of a represented class composes with the representing pullback. -/
theorem schemePullbackClassHom_pullbackPicardClass {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatIsSheaf L) :
    Stacks.Picard.schemePullbackClassHom f (pullbackPicardClass g L hL) =
      pullbackPicardClass (f ≫ g) L hL := by
  let c := picardClass Z.presheaf Z.ringCatIsSheaf L hL
  calc
    _ = Stacks.Picard.schemePullbackClass f (Stacks.Picard.schemePullbackClass g c) :=
      congrArg (Stacks.Picard.schemePullbackClassHom f) (schemePullbackClass_of_bundle g L hL).symm
    _ = Stacks.Picard.schemePullbackClass (f ≫ g) c := Stacks.Picard.schemePullbackClass_comp _ _ _
    _ = _ := schemePullbackClass_of_bundle (f ≫ g) L hL

variable [IsAbelianVariety K A]
variable (L : A.left.Modules)
variable (hL : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)

set_option backward.isDefEq.respectTransparency false in
/-- The weighted affine row class separates on the actual scheme product.
The factor degrees are exactly the entries of the diagonal Gram matrix. -/
theorem affineRow_externalFactors {Row : Type*} [Fintype Row] [DecidableEq Row]
    {n : ℕ} (rows : Matrix Row (Fin n) ℤ) (w : Row → ℤ) (P : Matrix (Fin n) (Fin n) ℤ)
    (points : Row → (FieldPoint ⟶ A)) (cube : Stacks.Groupoids.HasTheoremOfTheCube A)
    (symmetric : ((modulePullback (ι : A ⟶ A).left.toLRSHom.toShHom).obj L) ≅ L)
    (diag : (weightedGram (rows * P) w).IsDiag)
    (degree : SchemePic A.left →+ ℤ)
    (originDegree : degree (picardClass A.left.presheaf A.left.ringCatIsSheaf L hL) = 1)
    (translateDegree : ∀ t, degree (pullbackPicardClass (translate A (points t)).left L hL) = 1) :
    ∃ factors : Fin n → SchemePic A.left,
      Stacks.Picard.schemePullbackClassHom (matrixMorphism A P).left
        (∑ t, w t • pullbackPicardClass (affineRow A (rows t) (points t)).left L hL) =
        (∑ i, Stacks.Picard.schemePullbackClassHom (Pi.π (fun _ : Fin n => A) i).left (factors i)) ∧
      ∀ i, degree (factors i) = weightedGram (rows * P) w i i := by
  let T := power A n
  let x (i : Fin n) : Additive (T ⟶ A) := Additive.ofMul (Pi.π (fun _ : Fin n => A) i)
  let c (t : Row) : Additive (T ⟶ A) := Additive.ofMul (constantMap A T (points t))
  let origin := picardClass A.left.presheaf A.left.ringCatIsSheaf L hL
  let translated (i : Fin n) (t : Row) := pullbackPicardClass (translate A (points t)).left L hL
  let pull (i : Fin n) : SchemePic A.left →+ SchemePic T.left :=
    Stacks.Picard.schemePullbackClassHom (Pi.π (fun _ : Fin n => A) i).left
  have hOrigin (i : Fin n) : pullbackClass A L hL (x i) = pull i origin := by
    rw [pullbackClass_apply]
    exact (schemePullbackClass_of_bundle _ L hL).symm
  have hTranslated (i : Fin n) (t : Row) :
      pullbackClass A L hL (x i + c t) = pull i (translated i t) := by
    rw [pullbackClass_apply]
    change pullbackPicardClass
      ((Pi.π (fun _ : Fin n => A) i) * constantMap A T (points t)).left L hL = _
    rw [← comp_translate A, Over.comp_left]
    exact (schemePullbackClassHom_pullbackPicardClass _ _ L hL).symm
  obtain ⟨factors, equal, degrees⟩ := cube_weighted_affine_gram_externalFactors
    (pullbackClass_cube A L hL cube) (pullbackClass_symmetric A L hL symmetric)
    (rows * P) w x c (fun t => pullbackClass_constant A L hL T (points t)) diag
    degree pull origin originDegree translated (fun _ t => translateDegree t) hOrigin hTranslated
  refine ⟨factors, Eq.trans ?_ equal, degrees⟩
  rw [map_sum]
  simp only [map_zsmul]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  rw [pullbackClass_apply]
  change Stacks.Picard.schemePullbackClassHom (matrixMorphism A P).left
    (pullbackPicardClass (affineRow A (rows t) (points t)).left L hL) =
    pullbackPicardClass (affineRow A ((rows * P) t) (points t)).left L hL
  rw [schemePullbackClassHom_pullbackPicardClass, ← Over.comp_left, matrixMorphism_comp_affineRow]

end SemaevGeometry.StacksPicardDiagonal

#print axioms SemaevGeometry.StacksPicardDiagonal.affineRow_externalFactors
