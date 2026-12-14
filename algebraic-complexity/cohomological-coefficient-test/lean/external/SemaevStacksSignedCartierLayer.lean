module

public import SemaevStacksSignedComponentVanishing
public import SemaevStacksSignedCoordinateClass
public import SemaevStacksCartierFiltration
public import SemaevRationalMorphisms
public import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.Basic

/-!
# Cartier filtration on signed-sum fibres

An earlier signed fibre contributes its negative twist to the next layer.
This identifies the actual layer coefficient sheaf with the Picard-class
expression used for signed-component vanishing.
-/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksFibreVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open SemaevGeometry.SchemeFibre SemaevGeometry.StacksCartierFiltration
open SemaevGeometry.StacksPicardDiagonal SemaevGeometry.StacksProduct
open Stacks.Morphisms
open Stacks.Divisors (IsEffectiveCartierDivisor negativeTwistPicardClass)
open Stacks.SheafOfModules (picardClass pullbackPicardClass)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open scoped CategoryTheory.MonObj

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem isEffectiveCartierDivisor_finset_prod {X : Scheme.{u}} {J : Type*} [DecidableEq J]
    (D : J → X.IdealSheafData) [∀ j, IsEffectiveCartierDivisor (D j)] (s : Finset J) :
    IsEffectiveCartierDivisor (∏ j ∈ s, D j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top]; infer_instance
  | insert a s ha ih =>
    let := ih
    rw [Finset.prod_insert ha]
    infer_instance

private theorem negativeTwistPicardClass_finset_prod {X : Scheme.{u}}
    {J : Type*} [DecidableEq J] (D : J → X.IdealSheafData) [∀ j, IsEffectiveCartierDivisor (D j)]
    (s : Finset J) :
    let _ := isEffectiveCartierDivisor_finset_prod D s
    negativeTwistPicardClass (∏ j ∈ s, D j) = ∑ j ∈ s, negativeTwistPicardClass (D j) := by
  let _ := isEffectiveCartierDivisor_finset_prod D s
  have positive : Stacks.Divisors.picardClass (∏ j ∈ s, D j) =
      ∑ j ∈ s, Stacks.Divisors.picardClass (D j) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Stacks.Divisors.picardClass_congr (Finset.prod_empty.trans Scheme.IdealSheafData.one_eq_top),
        Stacks.Divisors.picardClass_top, Finset.sum_empty]
    | insert a s ha ih =>
      let _ := isEffectiveCartierDivisor_finset_prod D s
      rw [Stacks.Divisors.picardClass_congr (Finset.prod_insert ha),
        Stacks.Divisors.picardClass_mul, ih, Finset.sum_insert ha]
  calc
    _ = -Stacks.Divisors.picardClass (∏ j ∈ s, D j) := Stacks.Divisors.negativeTwistPicardClass_eq_neg _
    _ = -(∑ j ∈ s, Stacks.Divisors.picardClass (D j)) := congrArg Neg.neg positive
    _ = ∑ j ∈ s, -Stacks.Divisors.picardClass (D j) := by rw [Finset.sum_neg_distrib]
    _ = _ := Finset.sum_congr rfl fun j _ => (Stacks.Divisors.negativeTwistPicardClass_eq_neg (D j)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem picardClass_layer {X : Scheme.{u}} (D C : X.IdealSheafData)
    [IsEffectiveCartierDivisor D] (M : X.Modules)
    (hM : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M) :
    ∃ h : Stacks.SheafOfModules.IsInvertible C.subscheme.presheaf C.subscheme.ringCatIsSheaf
        (componentCoefficient D C M),
      picardClass C.subscheme.presheaf C.subscheme.ringCatIsSheaf (componentCoefficient D C M) h =
        Stacks.Picard.schemePullbackClassHom C.subschemeι
          (negativeTwistPicardClass D + picardClass X.presheaf X.ringCatIsSheaf M hM) := by
  let i := C.subschemeι
  let I : X.Modules := Stacks.Divisors.negativeTwist' D
  let hI := Stacks.Divisors.isInvertible_negativeTwist_picard D
  let hPullI := isInvertible_pullback i I hI
  let hPullM := isInvertible_pullback i M hM
  let hTensor := Stacks.SheafOfModules.isInvertible_schemeTensor C.subscheme _ _ hPullI hPullM
  refine ⟨hTensor, ?_⟩
  exact (Stacks.SheafOfModules.picardClass_schemeTensor _ _ _ hPullI hPullM).trans
    ((congrArg₂ (· + ·) (picardClass_pullback i I hI) (picardClass_pullback i M hM)).trans
      ((Stacks.Picard.schemePullbackClassHom i).map_add _ _).symm)

variable {K : Type u} [Field K]


variable (E : Over (Spec (CommRingCat.of K))) [GrpObj E] [IsCommMonObj E]

set_option backward.isDefEq.respectTransparency false in
/-- Pulling the ambient coordinate class and the preceding ideal classes back to the signed
fibre gives exactly its normalized component class. -/
theorem signedComponentClass_eq_pullback {k m : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    [Flat E.hom] [IsClosedImmersion (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left]
    (origin : IsEffectiveCartierDivisor (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker) (A B : ℤ)
    (signs : Fin (k+m+1) → Bool) (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E)
    (previous : J → Fin (k+m+1) → Bool) (previousTarget : J → ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E))
    (multiplicity : J → ℕ) :
    let O := (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker
    let _ := origin
    let L := Stacks.Divisors.invertibleSheaf' O
    let hL := Stacks.Divisors.isInvertible_invertibleSheaf_picard O
    let previousIdeal (j : J) := signedFibreIdeal E (previous j) (previousTarget j)
    let _ (j : J) := signedFibreIdeal_isEffectiveCartier E origin (previous j) (previousTarget j)
    let _ := isEffectiveCartierDivisor_finset_prod (fun j => previousIdeal j ^ multiplicity j) Finset.univ
    signedComponentClass E L hL A B (fun j => (multiplicity j : ℤ)) signs target previous previousTarget =
      Stacks.Picard.schemePullbackClassHom (signedSumFibreι E signs target).left
        (signedCoordinateClass (k := k) (m := m) E A B L hL +
          negativeTwistPicardClass (∏ j, previousIdeal j ^ multiplicity j)) := by
  dsimp only
  let O := (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker
  let _ := origin
  let L := Stacks.Divisors.invertibleSheaf' O
  let hL := Stacks.Divisors.isInvertible_invertibleSheaf_picard O
  let D (j : J) := signedFibreIdeal E (previous j) (previousTarget j)
  let _ (j : J) := signedFibreIdeal_isEffectiveCartier E origin (previous j) (previousTarget j)
  let _ := isEffectiveCartierDivisor_finset_prod (fun j => D j ^ multiplicity j) Finset.univ
  rw [signedComponentClass, Fintype.sum_sum_type, map_add, signedCoordinateClass,
    negativeTwistPicardClass_finset_prod, map_sum, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [map_zsmul, schemePullbackClassHom_pullbackPicardClass, ← Over.comp_left]
    rfl
  · apply Finset.sum_congr rfl
    intro t _
    have hD : negativeTwistPicardClass (D t ^ multiplicity t) =
        (-(multiplicity t : ℤ)) •
          pullbackPicardClass (signedSumDifference E (previous t) (previousTarget t)).left L hL := by
      rw [Stacks.Divisors.negativeTwistPicardClass_eq_neg, Stacks.Divisors.picardClass_pow, ← zsmul_neg,
        ← Stacks.Divisors.negativeTwistPicardClass_eq_neg,
        signedFibreIdeal_negativePicardClass E origin, zsmul_neg, neg_zsmul]
    rw [hD, map_zsmul, schemePullbackClassHom_pullbackPicardClass, ← Over.comp_left]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The layer sheaf used by the Cartier filtration vanishes below the number of angular
coordinates. Only the rank theorem for scalar multiplication and the ambient coordinate
class identification are needed at this stage. -/
theorem isZero_Hgroup_signedCartierLayer {p k m : ℕ} [Fact p.Prime] [CharP K p]
    [IsAbelianVariety K E] [IsCurve K E.hom] [Flat E.hom]
    [IsClosedImmersion (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left]
    (cube : Stacks.Groupoids.HasTheoremOfTheCube E)
    (two : (2 : ZMod p) ≠ 0)
    (rank : ∀ d : ℤ, (d : K) ≠ 0 → ∃ e : ℕ,
      IsFiniteLocallyFreeOfRank ((𝟙 E : E ⟶ E) ^ d).left e ∧ (e : K) ≠ 0)
    (origin : IsEffectiveCartierDivisor (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
    (dim : topologicalKrullDim E.left ≤ 1)
    (degreeOne : let _ := origin
      @invertibleCurveDegree K _ E.left E.hom _ dim
        (Stacks.Divisors.invertibleSheaf' (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
        (Stacks.Divisors.invertibleSheaf_isInvertible (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker) = 1)
    (A B : ℤ) (hB : 0 ≤ B) (inequality : (k : ℤ)*B < ((m : ℤ)+1)*A)
    (M : (power E (k+m+1)).left.Modules)
    (hM : Stacks.SheafOfModules.IsInvertible (power E (k+m+1)).left.presheaf
      (power E (k+m+1)).left.ringCatIsSheaf M)
    (ambientClass : let _ := origin
      picardClass (power E (k+m+1)).left.presheaf (power E (k+m+1)).left.ringCatIsSheaf M hM =
        signedCoordinateClass (k := k) (m := m) E A B
          (Stacks.Divisors.invertibleSheaf' (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
          (Stacks.Divisors.isInvertible_invertibleSheaf_picard (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker))
    {J : Type*} [Fintype J] [DecidableEq J]
    (signs : Fin (k+m+1) → Bool) (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E)
    (previous : J → Fin (k+m+1) → Bool) (previousTarget : J → ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E))
    (multiplicity : J → ℕ) {q : ℕ} (below : q < k) :
    let C := signedFibreIdeal E signs target
    let D := ∏ j, signedFibreIdeal E (previous j) (previousTarget j) ^ multiplicity j
    IsZero (Hgroup C.subscheme.ringCatSheaf ⊤ q (componentCoefficient D C M)) := by
  let _ := origin
  let O := (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker
  let L := Stacks.Divisors.invertibleSheaf' O
  let hL := Stacks.Divisors.isInvertible_invertibleSheaf_picard O
  let C := signedFibreIdeal E signs target
  let D := ∏ j, signedFibreIdeal E (previous j) (previousTarget j) ^ multiplicity j
  let _ (j : J) := signedFibreIdeal_isEffectiveCartier E origin (previous j) (previousTarget j)
  let _ : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor_finset_prod _ Finset.univ
  let i := (signedSumFibreι E signs target).left
  let _ : IsClosedImmersion i := signedSumFibre_isClosedImmersion_of_closed_origin E signs target
  let e : (signedSumFibre E signs target).left ≅ C.subscheme := asIso i.toImage
  let F := componentCoefficient D C M
  obtain ⟨hF, classF⟩ := picardClass_layer D C M hM
  let G := (Scheme.Modules.pullback e.hom).obj F
  let hG := isInvertible_pullback e.hom F hF
  have classes : picardClass (signedSumFibre E signs target).left.presheaf
        (signedSumFibre E signs target).left.ringCatIsSheaf G hG =
      signedComponentClass E L hL A B (fun j => (multiplicity j : ℤ)) signs target previous previousTarget := by
    let Dclass := negativeTwistPicardClass D
    let Mclass := picardClass (power E (k+m+1)).left.presheaf (power E (k+m+1)).left.ringCatIsSheaf M hM
    let coords := signedCoordinateClass (k := k) (m := m) E A B L hL
    let pull := Stacks.Picard.schemePullbackClassHom i
    have comp : e.hom ≫ C.subschemeι = i := i.toImage_imageι
    have ambient : Dclass + Mclass = coords + Dclass :=
      (congrArg (Dclass + ·) ambientClass).trans (add_comm Dclass coords)
    calc
      _ = Stacks.Picard.schemePullbackClassHom e.hom
          (picardClass C.subscheme.presheaf C.subscheme.ringCatIsSheaf F hF) :=
        picardClass_pullback e.hom F hF
      _ = Stacks.Picard.schemePullbackClassHom e.hom
          (Stacks.Picard.schemePullbackClassHom C.subschemeι (Dclass + Mclass)) :=
        congrArg (Stacks.Picard.schemePullbackClassHom e.hom) classF
      _ = Stacks.Picard.schemePullbackClassHom (e.hom ≫ C.subschemeι) (Dclass + Mclass) :=
        Stacks.Picard.schemePullbackClass_comp e.hom C.subschemeι _
      _ = pull (Dclass + Mclass) := congrArg (fun f => Stacks.Picard.schemePullbackClassHom f _) comp
      _ = pull (coords + Dclass) := congrArg pull ambient
      _ = _ := (signedComponentClass_eq_pullback E origin A B signs target previous previousTarget multiplicity).symm
  have h := isZero_Hgroup_signedComponent_below E cube two rank L hL (originInvertibleSheaf_symm E origin)
    dim degreeOne A B hB inequality (fun j => (multiplicity j : ℤ)) (fun _ => Int.natCast_nonneg _)
    signs target previous previousTarget G hG classes below
  let _ : F.IsQuasicoherent := quasicoherent_of_invertible F hF
  exact (isZero_Hgroup_pullback_iso_iff e.hom F q).mp h

private theorem isZero_Hgroup_bot_of_isQuasicoherent {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] (q : ℕ) : IsZero (Hgroup X.ringCatSheaf (⊥ : X.Opens) q F) := by
  cases q with
  | zero =>
      have cover : (⊥ : Sieve (⊥ : X.Opens)) ∈ Opens.grothendieckTopology X (⊥ : X.Opens) :=
        (Opens.mem_grothendieckTopology (T := X) (U := ⊥) (S := ⊥)).2 (by simp)
      have : PreservesFiniteLimits (secF X.ringCatSheaf (⊥ : X.Opens)) :=
        inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf X.ringCatSheaf ⋙
          sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (⊥ : X.Opens))))
      have h : IsZero ((secF X.ringCatSheaf (⊥ : X.Opens)).obj F) :=
        (Sheaf.isTerminalOfBotCover ((SheafOfModules.toSheaf X.ringCatSheaf).obj F)
          (⊥ : X.Opens) cover).isZero
      exact h.of_iso ((secF X.ringCatSheaf (⊥ : X.Opens)).rightDerivedZeroIsoSelf.app F)
  | succ q =>
      exact Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F ⊥
        (isAffineOpen_bot X) (q+1) (Nat.zero_lt_succ q)

set_option backward.isDefEq.respectTransparency false in
/-- The signed-fibre support cover propagates the individual layer vanishing to the full
pulled-back divisor, including its scheme-theoretic multiplicities. -/
theorem isZero_Hgroup_of_signedFibre_support_cover {p k m : ℕ} [Fact p.Prime] [CharP K p]
    [IsAbelianVariety K E] [IsCurve K E.hom] [Flat E.hom] [UniversallyOpen E.hom]
    [IsClosedImmersion (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left]
    (cube : Stacks.Groupoids.HasTheoremOfTheCube E)
    (two : (2 : ZMod p) ≠ 0)
    (rank : ∀ d : ℤ, (d : K) ≠ 0 → ∃ e : ℕ,
      IsFiniteLocallyFreeOfRank ((𝟙 E : E ⟶ E) ^ d).left e ∧ (e : K) ≠ 0)
    (origin : IsEffectiveCartierDivisor (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
    (dim : topologicalKrullDim E.left ≤ 1)
    (degreeOne : let _ := origin
      @invertibleCurveDegree K _ E.left E.hom _ dim
        (Stacks.Divisors.invertibleSheaf' (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
        (Stacks.Divisors.invertibleSheaf_isInvertible (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker) = 1)
    (A B : ℤ) (hB : 0 ≤ B) (inequality : (k : ℤ)*B < ((m : ℤ)+1)*A)
    (M : (power E (k+m+1)).left.Modules)
    (hM : Stacks.SheafOfModules.IsInvertible (power E (k+m+1)).left.presheaf
      (power E (k+m+1)).left.ringCatIsSheaf M)
    (ambientClass : let _ := origin
      picardClass (power E (k+m+1)).left.presheaf (power E (k+m+1)).left.ringCatIsSheaf M hM =
        signedCoordinateClass (k := k) (m := m) E A B
          (Stacks.Divisors.invertibleSheaf' (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker)
          (Stacks.Divisors.isInvertible_invertibleSheaf_picard (1 : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E).left.ker))
    (target : (𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) (Z : (power E (k+m+1)).left.IdealSheafData) (cartierZ : IsEffectiveCartierDivisor Z)
    (cover : ∀ x ∈ Z.supportSet, ∃ signs : Fin (k+m+1) → Bool,
      x ∈ (signedFibreIdeal E signs target).supportSet)
    {q : ℕ} (below : q < k) :
    IsZero (Hgroup Z.subscheme.ringCatSheaf ⊤ q ((Scheme.Modules.pullback Z.subschemeι).obj M)) := by
  classical
  let X := power E (k+m+1)
  let components (s : Fin (k+m+1) → Bool) := signedFibreIdeal E s target
  let _ (s : Fin (k+m+1) → Bool) := signedFibreIdeal_isEffectiveCartier E origin s target
  let _ : IsProper X.hom := power_property E @IsProper inferInstance (k+m+1)
  let _ : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let _ : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let _ : IsNoetherian X.left := .mk
  let _ := hM
  have integral (s : Fin (k+m+1) → Bool) : IsIntegral (components s).subscheme := by
    let i := (signedSumFibreι E s target).left
    let _ : IsClosedImmersion i := signedSumFibre_isClosedImmersion_of_closed_origin E s target
    let iso := (normalizedSignedFibreIso E s target).hom
    let _ : IsIso iso.left := inferInstanceAs (IsIso ((Over.forget (Spec (CommRingCat.of K))).map iso))
    let _ : IsIntegral (power E (k+m)).left := SemaevGeometry.over_power_isIntegral E (k+m)
    exact IsIntegral.of_isIso (iso.left ≫ i.toImage)
  have productEq (a : (Fin (k+m+1) → Bool) →₀ ℕ) :
      componentProduct components a = ∏ j, components j ^ a j :=
    a.prod_fintype _ (fun _ => pow_zero _)
  have qc_of_invertible {Y : Scheme.{u}} (F : Y.Modules)
      (hF : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf F) : F.IsQuasicoherent := by
    let _ : Stacks.Ample.IsInvertibleModule Y F :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp hF
    exact Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule F
  apply isZero_Hgroup_of_cartier_support_cover Z cartierZ components
    (fun s => ⟨integral s, signedFibreIdeal_isEffectiveCartier E origin s target⟩) cover M q
  · intro a
    exact qc_of_invertible _ (isInvertible_pullback _ M hM)
  · intro a s
    let _ : IsEffectiveCartierDivisor (componentProduct components a) := by
      rw [productEq]
      exact isEffectiveCartierDivisor_finset_prod _ Finset.univ
    obtain ⟨inv, _⟩ := picardClass_layer (componentProduct components a) (components s) M hM
    exact qc_of_invertible _ inv
  · let empty := (componentProduct components 0).subscheme
    let _ : IsEmpty empty := by
      change IsEmpty (componentProduct components 0).subscheme
      rw [componentProduct, Finsupp.prod_zero_index, Scheme.IdealSheafData.one_eq_top]
      infer_instance
    have opensEq : (⊤ : empty.Opens) = ⊥ := by
      ext x
      exact (IsEmpty.false x).elim
    change IsZero (Hgroup empty.ringCatSheaf ⊤ q _)
    rw [opensEq]
    let _ := qc_of_invertible _ (isInvertible_pullback
      (componentProduct components 0).subschemeι M hM)
    exact isZero_Hgroup_bot_of_isQuasicoherent _ _
  · intro a s
    rw [productEq]
    exact isZero_Hgroup_signedCartierLayer E cube two rank origin dim degreeOne A B hB inequality M hM
      ambientClass s target id (fun _ => target) a below

end SemaevGeometry.StacksFibreVanishing

#print axioms SemaevGeometry.StacksFibreVanishing.signedComponentClass_eq_pullback
#print axioms SemaevGeometry.StacksFibreVanishing.isZero_Hgroup_signedCartierLayer
#print axioms SemaevGeometry.StacksFibreVanishing.isZero_Hgroup_of_signedFibre_support_cover
