module

public import SemaevStacksAffinePicard

/-! The affine rows of the normalized signed fibre, expressed as Picard classes. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksPicardDiagonal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open RingedSpaceModuleAdjunction SemaevGeometry.SchemeFibre
open Stacks.SheafOfModules (pullbackPicardClass)
open scoped CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K]

variable (E : Over (Spec (CommRingCat.of K))) [GrpObj E] [IsCommMonObj E]

variable {k m : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

local notation "Row" => Option (Fin k ⊕ Fin m) ⊕ J
local notation "tailIndex" => (finSumFinEquiv : (Fin k ⊕ Fin m) ≃ Fin (k+m))

/-- The normalized coefficients for restrictions of earlier signed sums. -/
def earlierSignedRows (signs : Fin (k+m+1) → Bool) (previous : J → Fin (k+m+1) → Bool) :
    Matrix J (Fin k ⊕ Fin m) ℤ :=
  Matrix.of fun j i => priorSignedRow signs (previous j) (tailIndex i)

/-- The constants of the affine rows on the normalized component. -/
def signedComponentRowPoints (signs : Fin (k+m+1) → Bool)
    (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) (previous : J → Fin (k+m+1) → Bool)
    (previousTarget : J → ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E)) : Row → ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) :=
  Sum.elim (fun t => t.elim target (fun _ => 1)) (fun j =>
    target ^ (signedCoefficient (previous j 0) * signedCoefficient (signs 0)) * (previousTarget j)⁻¹)

/-- The component maps underlying the coordinate restrictions and earlier divisor terms. -/
def signedComponentMaps (signs : Fin (k+m+1) → Bool)
    (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) (previous : J → Fin (k+m+1) → Bool)
    (previousTarget : J → ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E)) : Row → (signedSumFibre E signs target ⟶ E) :=
  let i := signedSumFibreι E signs target
  Sum.elim (fun j => i ≫ Pi.π (fun _ : Fin (k+m+1) => E)
    (j.elim 0 (fun t => (tailIndex t).succ)))
    (fun j => i ≫ signedSumDifference E (previous j) (previousTarget j))

/-- The twist weights have the signs of the actual bundle and of the negative earlier
divisor, rather than the signs of its inverse. -/
def signedComponentWeights (A B : ℤ) (multiplicity : J → ℤ) : Row → ℤ :=
  -Sum.elim (signedComponentCoordinateWeights k m A B) multiplicity

variable (L : E.left.Modules)
variable (hL : Stacks.SheafOfModules.IsInvertible E.left.presheaf E.left.ringCatIsSheaf L)

/-- The class on the component after restriction of the coordinate twists and the earlier
effective divisors, expressed with the degree-one origin bundle as each factor's unit. -/
def signedComponentClass (A B : ℤ) (multiplicity : J → ℤ)
    (signs : Fin (k+m+1) → Bool) (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E)
    (previous : J → Fin (k+m+1) → Bool) (previousTarget : J → ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E)) :
    SchemePic (signedSumFibre E signs target).left :=
  ∑ t : Row, signedComponentWeights (k := k) (m := m) A B multiplicity t •
    pullbackPicardClass (signedComponentMaps E signs target previous previousTarget t).left L hL

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackPicardClass_signedCoefficient {T : Over (Spec (CommRingCat.of K))} (f : T ⟶ E)
    (symmetric : (modulePullback (ι : E ⟶ E).left.toLRSHom.toShHom).obj L ≅ L)
    (negative : Bool) :
    pullbackPicardClass (f ^ signedCoefficient negative).left L hL =
      pullbackPicardClass f.left L hL := by
  cases negative
  · simp [signedCoefficient]
  · change pullbackPicardClass (f ^ (-1 : ℤ)).left L hL = pullbackPicardClass f.left L hL
    rw [zpow_neg, zpow_one]
    exact pullbackClass_symmetric E L hL symmetric (Additive.ofMul f)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
omit [DecidableEq J] in
/-- The normalized component has exactly the affine rows of the diagonalization, including
the translates contributed by preceding signed divisors. -/
theorem signedComponentClass_normalized (A B : ℤ) (multiplicity : J → ℤ)
    (signs : Fin (k+m+1) → Bool) (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E)
    (previous : J → Fin (k+m+1) → Bool) (previousTarget : J → ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E))
    (symmetric : (modulePullback (ι : E ⟶ E).left.toLRSHom.toShHom).obj L ≅ L) :
    Stacks.Picard.schemePullbackClassHom (normalizedSignedFibreIso E signs target).hom.left
      (signedComponentClass E L hL A B multiplicity signs target previous previousTarget) =
    ∑ t : Row, signedComponentWeights (k := k) (m := m) A B multiplicity t •
      pullbackPicardClass (affineRow E (signedComponentRowsFin (earlierSignedRows signs previous) t)
        (signedComponentRowPoints E signs target previous previousTarget t)).left L hL := by
  rw [signedComponentClass, map_sum]
  simp only [map_zsmul]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  rw [schemePullbackClassHom_pullbackPicardClass, ← Over.comp_left, ← affinePowerRow_eq_affineRow]
  cases t with
  | inl t =>
    cases t with
    | none =>
      rw [signedComponentRowsFin_head]
      change pullbackPicardClass
        ((normalizedSignedFibreIso E signs target).hom ≫ signedSumFibreι E signs target ≫
          Pi.π (fun _ : Fin (k+m+1) => E) 0).left L hL =
        pullbackPicardClass (affinePowerRow E (fun _ : Fin (k+m) => -1) target).left L hL
      rw [← pullbackPicardClass_signedCoefficient E L hL _ symmetric (signs 0),
        normalizedSignedFibre_head_affine]
    | some t =>
      rw [signedComponentRowsFin_tail]
      change pullbackPicardClass
        ((normalizedSignedFibreIso E signs target).hom ≫ signedSumFibreι E signs target ≫
          Pi.π (fun _ : Fin (k+m+1) => E) (tailIndex t).succ).left L hL =
        pullbackPicardClass (affinePowerRow E (fun i => if t = (tailIndex).symm i then 1 else 0) 1).left L hL
      rw [← pullbackPicardClass_signedCoefficient E L hL _ symmetric (signs (tailIndex t).succ),
        normalizedSignedFibre_tail_affine]
      simp only [Equiv.eq_symm_apply]
  | inr t =>
    rw [signedComponentRowsFin_prior]
    change pullbackPicardClass
      ((normalizedSignedFibreIso E signs target).hom ≫ signedSumFibreι E signs target ≫
        signedSumDifference E (previous t) (previousTarget t)).left L hL =
      pullbackPicardClass (affinePowerRow E
        (fun i => priorSignedRow signs (previous t) (tailIndex ((tailIndex).symm i)))
        (target ^ (signedCoefficient (previous t 0) * signedCoefficient (signs 0)) *
          (previousTarget t)⁻¹)).left L hL
    rw [normalizedSignedFibre_prior_affine]
    simp only [Equiv.apply_symm_apply]

end SemaevGeometry.StacksPicardDiagonal

#print axioms SemaevGeometry.StacksPicardDiagonal.signedComponentClass_normalized
