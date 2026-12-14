module

public import SemaevStacksProductPicard
public import SemaevStacksSignedFibrePicard
public import SemaevStacksSignedRows
public import SemaevStacksCurveDegree
public import SemaevStacksCurvePicardDegree

/-!
# Line bundles on signed-sum components

The signed-fibre ideal is pulled back from the origin. On each normalized
component the coordinate twists and earlier divisor terms give the actual
affine rows used in the polarization and diagonalization.
-/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksPicardDiagonal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open RingedSpaceModuleAdjunction SemaevGeometry.SchemeFibre
open SemaevGeometry.StacksFibreVanishing
open Stacks.SheafOfModules (pullbackPicardClass)
open scoped CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K]


variable (E : Over (Spec (CommRingCat.of K))) [GrpObj E] [IsCommMonObj E]

variable {k m : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

local notation "Row" => Option (Fin k ⊕ Fin m) ⊕ J

variable (L : E.left.Modules)
variable (hL : Stacks.SheafOfModules.IsInvertible E.left.presheaf E.left.ringCatIsSheaf L)

set_option backward.isDefEq.respectTransparency false in
private theorem translate_degree [IsProper E.hom] [IsCurve K E.hom] (dim : topologicalKrullDim E.left ≤ 1)
    (p : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) :
    curvePicardDegree K E.hom dim (pullbackPicardClass (translate E p).left L hL) =
      @invertibleCurveDegree K _ E.left E.hom _ dim L
        (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL) := by
  let f := (translate E p).left
  let : IsIso f := isIso_translate_left E p
  let : Stacks.SheafOfModules.IsInvertible E.left.presheaf E.left.ringCatIsSheaf L := hL
  let invPull := isInvertible_pullback f L hL
  calc
    _ = curvePicardDegree K E.hom dim
        (Stacks.SheafOfModules.picardClass E.left.presheaf E.left.ringCatIsSheaf
          ((Scheme.Modules.pullback f).obj L) invPull) :=
      congrArg (curvePicardDegree K E.hom dim)
        (Stacks.SheafOfModules.pullbackPicardClass_eq_picardClass f L hL invPull)
    _ = @invertibleCurveDegree K _ E.left E.hom _ dim ((Scheme.Modules.pullback f).obj L)
        (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ invPull) :=
      curvePicardDegree_picardClass K E.hom dim _ invPull
    _ = _ := invertibleCurveDegree_pullback_eq_of_over_aut E.hom dim f (Over.w (translate E p)) L

set_option backward.isDefEq.respectTransparency false in
/-- The normalized component admits a prime-to-characteristic matrix pullback whose
line-bundle class is an external product with at least `k` negative-degree factors. -/
theorem signedComponentClass_externalFactors [IsAbelianVariety K E] [IsCurve K E.hom] {p : ℕ} [Fact p.Prime]
    (cube : Stacks.Groupoids.HasTheoremOfTheCube E)
    (two : (2 : ZMod p) ≠ 0) (A B : ℤ) (hB : 0 ≤ B) (inequality : (k : ℤ)*B < ((m : ℤ)+1)*A)
    (multiplicity : J → ℤ) (nonnegative : ∀ j, 0 ≤ multiplicity j)
    (signs : Fin (k+m+1) → Bool) (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E)
    (previous : J → Fin (k+m+1) → Bool) (previousTarget : J → ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E))
    (symmetric : (modulePullback (ι : E ⟶ E).left.toLRSHom.toShHom).obj L ≅ L)
    (dim : topologicalKrullDim E.left ≤ 1) (originDegree : @invertibleCurveDegree K _ E.left E.hom _ dim L
        (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL) = 1) :
    ∃ (P : Matrix (Fin (k+m)) (Fin (k+m)) ℤ) (factors : Fin (k+m) → SchemePic E.left),
      (P.det : ZMod p) ≠ 0 ∧
      k ≤ Fintype.card {i // curvePicardDegree K E.hom dim (factors i) < 0} ∧
      Stacks.Picard.schemePullbackClassHom (matrixMorphism E P).left
        (Stacks.Picard.schemePullbackClassHom (normalizedSignedFibreIso E signs target).hom.left
          (signedComponentClass E L hL A B multiplicity signs target previous previousTarget)) =
        ∑ i, Stacks.Picard.schemePullbackClassHom (Pi.π (fun _ : Fin (k+m) => E) i).left (factors i) := by
  let rows := signedComponentRowsFin (earlierSignedRows signs previous)
  let w := signedComponentWeights (k := k) (m := m) A B multiplicity
  let points := signedComponentRowPoints E signs target previous previousTarget
  let degree := curvePicardDegree K E.hom dim
  obtain ⟨P, det, diagonal, negative⟩ := signedComponent_diagonal_negative_fin two A B hB inequality
    (earlierSignedRows signs previous) multiplicity nonnegative
  have degOrigin : degree (Stacks.SheafOfModules.picardClass E.left.presheaf E.left.ringCatIsSheaf L hL) = 1 :=
    (curvePicardDegree_picardClass K E.hom dim L hL).trans originDegree
  have degTranslate (t : Row) : degree (pullbackPicardClass (translate E (points t)).left L hL) = 1 :=
    (translate_degree E L hL dim (points t)).trans originDegree
  obtain ⟨factors, equal, degrees⟩ := affineRow_externalFactors E L hL rows w P points
    cube symmetric diagonal degree degOrigin degTranslate
  have cardEq : Fintype.card {i // degree (factors i) < 0} =
      Fintype.card {i // weightedGram (rows * P) w i i < 0} :=
    Fintype.card_congr ((Equiv.refl (Fin (k+m))).subtypeEquiv fun i => by rw [Equiv.refl_apply, degrees i])
  refine ⟨P, factors, det, cardEq.symm ▸ negative, ?_⟩
  rw [signedComponentClass_normalized E L hL A B multiplicity signs target previous previousTarget symmetric]
  exact equal

end SemaevGeometry.StacksPicardDiagonal

#print axioms SemaevGeometry.StacksPicardDiagonal.signedComponentClass_externalFactors
