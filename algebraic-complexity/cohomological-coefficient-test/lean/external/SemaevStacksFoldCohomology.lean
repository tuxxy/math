module

public import SemaevStacksBinaryCohomology
public import SemaevStacksFoldBox
public import SemaevStacksTensorSplit
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic

/-! Iterating the Künneth formula for products whose factors have concentrated cohomology. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CechKunneth Stacks.Cech.Hypercohomology Stacks.Tag01VSPullbackTensor PiTensorProduct
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u

namespace SemaevGeometry.StacksProduct

variable (k : Type u) [Field k]

variable {k} (X : Over (Spec (.of k))) [IsSeparated X.hom] [QuasiCompact X.hom]

omit [IsSeparated X.hom] in
private theorem foldProduct_quasiCompact (n : ℕ) : QuasiCompact (foldProduct X n).hom := by
  induction n with
  | zero =>
    change QuasiCompact (𝟙 (Spec (.of k)))
    infer_instance
  | succ n ih =>
    let : QuasiCompact (foldProduct X n).hom := ih
    change QuasiCompact (pullback.fst X.hom (foldProduct X n).hom ≫ X.hom)
    infer_instance

private instance foldProduct_compactSpace (n : ℕ) : CompactSpace (foldProduct X n).left := by
  let : QuasiCompact (foldProduct X n).hom := foldProduct_quasiCompact X n
  exact QuasiCompact.compactSpace_of_compactSpace (foldProduct X n).hom

private instance factor_compactSpace : CompactSpace X.left :=
  QuasiCompact.compactSpace_of_compactSpace X.hom

private instance foldProduct_affineDiagonal (n : ℕ) :
    IsAffineHom (pullback.diagonal (terminal.from (foldProduct X n).left)) := by
  let : (foldProduct X n).left.IsSeparated := foldProduct_left_isSeparated X n
  infer_instance

private instance factor_affineDiagonal : IsAffineHom (pullback.diagonal (terminal.from X.left)) := by
  let : X.left.IsSeparated := by
    constructor
    rw [← terminal.comp_from X.hom]
    infer_instance
  infer_instance

omit [IsSeparated X.hom] [QuasiCompact X.hom] in
private theorem foldBox_isQuasicoherent {n : ℕ} (F : Fin n → X.left.Modules)
    (hq : ∀ i, (F i).IsQuasicoherent) : (foldBox X F).IsQuasicoherent := by
  induction n with
  | zero => exact Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _
  | succ n ih =>
    change (externalTensorProduct X.hom (foldProduct X n).hom (F 0)
      (foldBox X (fun i => F i.succ))).IsQuasicoherent
    let : (F 0).IsQuasicoherent := hq 0
    let : (foldBox X (fun i => F i.succ)).IsQuasicoherent := ih _ (fun i => hq i.succ)
    infer_instance

private theorem spec_unit_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero (cohomologyK (𝟙 (Spec (.of k))) (SheafOfModules.unit (Spec (.of k)).ringCatSheaf) n) := by
  let Z := Spec (.of k)
  let U := SheafOfModules.unit Z.ringCatSheaf
  let : U.IsQuasicoherent := Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit Z
  have hz := Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen Z U ⊤
    (isAffineOpen_top Z) n (Nat.pos_iff_ne_zero.mpr hn)
  exact Functor.map_isZero _ (Stacks.Cohomology.Cech.isZero_rightDerived_evaluation_of_isZero_hgroup
    Z ⊤ U n hz)

/-- Cohomology of the folded external tensor product is concentrated in the sum of factor degrees. -/
theorem foldCohomology_isZero {n : ℕ} (F : Fin n → X.left.Modules) (q : Fin n → ℕ)
    (hQ : ∀ i, (F i).IsQuasicoherent)
    (hF : ∀ i j, j ≠ q i → IsZero (cohomologyK X.hom (F i) j))
    (j : ℕ) (hj : j ≠ ∑ i, q i) :
    IsZero (cohomologyK (foldProduct X n).hom (foldBox X F) j) := by
  induction n generalizing j with
  | zero =>
    exact spec_unit_isZero j (by simpa using hj)
  | succ n ih =>
    let Y := foldProduct X n
    let G := foldBox X (fun i => F i.succ)
    let : (F 0).IsQuasicoherent := hQ 0
    let : G.IsQuasicoherent := foldBox_isQuasicoherent X _ (fun i => hQ i.succ)
    rw [Fin.sum_univ_succ] at hj
    exact isZero_binaryCohomology X.hom Y.hom
      (finiteAffineCover X.left) (finiteAffineCover Y.left) (q 0) (∑ i : Fin n, q i.succ) j
      (hF 0) (fun deg h => ih _ _ (fun i => hQ i.succ) (fun i => hF i.succ) deg h) hj

private def spec_unit_H0 :
    cohomologyK (𝟙 (Spec (.of k))) (SheafOfModules.unit (Spec (.of k)).ringCatSheaf) 0 ≃ₗ[k] k := by
  let Z := Spec (.of k)
  let U := SheafOfModules.unit Z.ringCatSheaf
  let φ := structureRingHom (𝟙 Z)
  let Γ := Γ(Z, ⊤)
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let H0 := ((Stacks.Cohomology.sectionsFunctor Z ⊤).rightDerivedZeroIsoSelf).app U
  let E : ↑((ModuleCat.restrictScalars φ).obj (ModuleCat.of Γ Γ)) ≃ₗ[k] k :=
    { toEquiv := e.toEquiv
      map_add' := map_add e
      map_smul' := by
        intro a b
        change e (φ a * (show ↑Γ from b)) = a * e (show ↑Γ from b)
        rw [map_mul]
        congr 1
        change e (((Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appTop (𝟙 Z)).hom a) = a
        rw [Scheme.Hom.id_appTop, Category.comp_id]
        exact e.apply_symm_apply a }
  exact ((ModuleCat.restrictScalars φ).mapIso H0).toLinearEquiv.trans E


private def changeCohomologyDegree {Z : Scheme.{u}} {f : Z ⟶ Spec (.of k)} {F : Z.Modules}
    {a b : ℕ} (h : a = b) :
    cohomologyK f F a ≃ₗ[k] cohomologyK f F b := by
  cases h
  exact LinearEquiv.refl k _

private theorem cohomologyMap_changeDegree_symm {Z : Scheme.{u}} {f : Z ⟶ Spec (.of k)}
    {F G : Z.Modules} (α : F ⟶ G) {a b : ℕ} (h : a = b) (x : cohomologyK f F b) :
    cohomologyMap f a α ((changeCohomologyDegree (F := F) h).symm x) =
      (changeCohomologyDegree (F := G) h).symm (cohomologyMap f b α x) := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
private def foldHeadTailIso {n : ℕ} (F : Fin (n+1) → X.left.Modules) (q : Fin (n+1) → ℕ)
    (hQ : ∀ i, (F i).IsQuasicoherent)
    (hF : ∀ i j, j ≠ q i → IsZero (cohomologyK X.hom (F i) j)) :
    cohomologyK (foldProduct X (n+1)).hom (foldBox X F) (∑ i, q i) ≃ₗ[k]
      (↥(cohomologyK X.hom (F 0) (q 0)) ⊗[k]
        ↥(cohomologyK (foldProduct X n).hom (foldBox X (fun i => F i.succ)) (∑ i : Fin n, q i.succ))) := by
  let Y := foldProduct X n
  let G := foldBox X (fun i => F i.succ)
  let _ : (F 0).IsQuasicoherent := hQ 0
  let _ : G.IsQuasicoherent := foldBox_isQuasicoherent X _ (fun i => hQ i.succ)
  exact (changeCohomologyDegree (f := (foldProduct X (n+1)).hom) (F := foldBox X F)
    (Fin.sum_univ_succ q)).trans
      (binaryCohomologyIso X.hom Y.hom
        (finiteAffineCover X.left) (finiteAffineCover Y.left) (q 0) (∑ i : Fin n, q i.succ)
        (hF 0) (foldCohomology_isZero X _ _ (fun i => hQ i.succ) (fun i => hF i.succ)))

/-- The unique cohomology of a folded external product, in the order of the factors. -/
def foldCohomologyIso (X : Over (Spec (.of k))) [IsSeparated X.hom] [QuasiCompact X.hom] :
    {n : ℕ} → (F : Fin n → X.left.Modules) → (q : Fin n → ℕ) →
      (∀ i, (F i).IsQuasicoherent) →
      (∀ i j, j ≠ q i → IsZero (cohomologyK X.hom (F i) j)) →
      (cohomologyK (foldProduct X n).hom (foldBox X F) (∑ i, q i) ≃ₗ[k]
        (⨂[k] i, cohomologyK X.hom (F i) (q i)))
  | 0, F, q, _, _ =>
     (changeCohomologyDegree (f := (foldProduct X 0).hom) (F := foldBox X F)
      (show (∑ i : Fin 0, q i) = 0 by simp)).trans
        (spec_unit_H0.trans (isEmptyEquiv (R := k)
          (s := fun i : Fin 0 => ↥(cohomologyK X.hom (F i) (q i))) (Fin 0)).symm)
  | n+1, F, q, hQ, hF =>
    let tail := foldCohomologyIso X (fun i => F i.succ) (fun i => q i.succ)
      (fun i => hQ i.succ) (fun i => hF i.succ)
    (foldHeadTailIso X F q hQ hF).trans
      ((TensorProduct.congr (LinearEquiv.refl k _) tail).trans
        (splitFinTensor k (fun i => ↥(cohomologyK X.hom (F i) (q i)))).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem foldCohomologyIso_succ_symm_tprod {n : ℕ}
    (F : Fin (n+1) → X.left.Modules) (q : Fin (n+1) → ℕ)
    (hQ : ∀ i, (F i).IsQuasicoherent)
    (hF : ∀ i j, j ≠ q i → IsZero (cohomologyK X.hom (F i) j))
    (z : ∀ i, cohomologyK X.hom (F i) (q i)) :
    (foldCohomologyIso X F q hQ hF).symm (tprod k z) =
      (foldHeadTailIso X F q hQ hF).symm (z 0 ⊗ₜ[k]
        (foldCohomologyIso X (fun i => F i.succ) (fun i => q i.succ)
          (fun i => hQ i.succ) (fun i => hF i.succ)).symm (tprod k (fun i : Fin n => z i.succ))) := by
  let E := foldHeadTailIso X F q hQ hF
  let T := foldCohomologyIso X (fun i => F i.succ) (fun i => q i.succ)
    (fun i => hQ i.succ) (fun i => hF i.succ)
  change E.symm ((TensorProduct.congr (LinearEquiv.refl k _) T).symm
    (splitFinTensor k _ (tprod k z))) = _
  rw [splitFinTensor_tprod]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem cohomologyMap_apply_id {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (d : ℕ)
    {M : Z.Modules} (x : cohomologyK f M d) :
    cohomologyMap f d (𝟙 M) x = x := by
  let U := _root_.SheafOfModules.evaluation Z.ringCatSheaf (op ⊤)
  let V := ModuleCat.restrictScalars (structureRingHom f)
  have ec := (U.rightDerived d).map_id M
  have ev := V.map_id ((U.rightDerived d).obj M)
  have ea : V.map ((U.rightDerived d).map (𝟙 M)) = 𝟙 (cohomologyK f M d) :=
    (congrArg V.map ec).trans ev
  exact ConcreteCategory.congr_hom ea x

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cohomologyMap_foldHeadTail_symm_tmul {n : ℕ}
    (F G : Fin (n+1) → X.left.Modules) (q : Fin (n+1) → ℕ) (α : ∀ i, F i ⟶ G i)
    (hFQ : ∀ i, (F i).IsQuasicoherent) (hGQ : ∀ i, (G i).IsQuasicoherent)
    (hF : ∀ i j, j ≠ q i → IsZero (cohomologyK X.hom (F i) j))
    (hG : ∀ i j, j ≠ q i → IsZero (cohomologyK X.hom (G i) j))
    (a : cohomologyK X.hom (F 0) (q 0))
    (b : cohomologyK (foldProduct X n).hom (foldBox X (fun i => F i.succ)) (∑ i : Fin n, q i.succ)) :
    cohomologyMap (foldProduct X (n+1)).hom (∑ i, q i) (foldMap X α)
      ((foldHeadTailIso X F q hFQ hF).symm (a ⊗ₜ[k] b)) =
      (foldHeadTailIso X G q hGQ hG).symm (cohomologyMap X.hom (q 0) (α 0) a ⊗ₜ[k]
        cohomologyMap (foldProduct X n).hom (∑ i : Fin n, q i.succ)
          (foldMap X (fun i => α i.succ)) b) := by
  let Y := foldProduct X n
  let Ft := foldBox X (fun i => F i.succ)
  let Gt := foldBox X (fun i => G i.succ)
  let m := foldMap X (fun i => α i.succ)
  let morphism := boxHom X.hom Y.hom (α 0) m
  let f := pullback.fst X.hom Y.hom ≫ X.hom
  let p := q 0
  let r := ∑ i : Fin n, q i.succ
  let h := Fin.sum_univ_succ q
  let _ : (F 0).IsQuasicoherent := hFQ 0
  let _ : Ft.IsQuasicoherent := foldBox_isQuasicoherent X _ (fun i => hFQ i.succ)
  let _ : (G 0).IsQuasicoherent := hGQ 0
  let _ : Gt.IsQuasicoherent := foldBox_isQuasicoherent X _ (fun i => hGQ i.succ)
  let hFt := foldCohomology_isZero X _ _ (fun i => hFQ i.succ) (fun i => hF i.succ)
  let hGt := foldCohomology_isZero X _ _ (fun i => hGQ i.succ) (fun i => hG i.succ)
  let EF := binaryCohomologyIso X.hom Y.hom
    (finiteAffineCover X.left) (finiteAffineCover Y.left) p r (hF 0) hFt
  let EG := binaryCohomologyIso X.hom Y.hom
    (finiteAffineCover X.left) (finiteAffineCover Y.left) p r (hG 0) hGt
  have base := cohomologyMap_changeDegree_symm (f := f) morphism h (EF.symm (a ⊗ₜ[k] b))
  have next := cohomologyMap_binaryIso_symm_apply X.hom Y.hom
    (finiteAffineCover X.left) (finiteAffineCover Y.left)
    (α 0) m p r (hF 0) (hG 0) hFt hGt (a ⊗ₜ[k] b)
  change cohomologyMap f (∑ i, q i) morphism
      ((changeCohomologyDegree (f := f) h).symm (EF.symm (a ⊗ₜ[k] b))) =
    (changeCohomologyDegree (f := f) h).symm
      (EG.symm (cohomologyMap X.hom p (α 0) a ⊗ₜ[k] cohomologyMap Y.hom r m b))
  exact base.trans (congrArg (changeCohomologyDegree (f := f) h).symm
    (next.trans (congrArg EG.symm (TensorProduct.map_tmul _ _ _ _))))

/-- Multiplication by an external product of sheaf maps acts factor by factor on cohomology. -/
theorem cohomologyMap_foldIso_symm_tprod {n : ℕ}
    (F G : Fin n → X.left.Modules) (q : Fin n → ℕ) (α : ∀ i, F i ⟶ G i)
    (hFQ : ∀ i, (F i).IsQuasicoherent) (hGQ : ∀ i, (G i).IsQuasicoherent)
    (hF : ∀ i j, j ≠ q i → IsZero (cohomologyK X.hom (F i) j))
    (hG : ∀ i j, j ≠ q i → IsZero (cohomologyK X.hom (G i) j))
    (z : ∀ i, cohomologyK X.hom (F i) (q i)) :
    cohomologyMap (foldProduct X n).hom (∑ i, q i) (foldMap X α)
      ((foldCohomologyIso X F q hFQ hF).symm (tprod k z)) =
      (foldCohomologyIso X G q hGQ hG).symm
        (tprod k (fun i => cohomologyMap X.hom (q i) (α i) (z i))) := by
  induction n with
  | zero =>
    have hFG : F = G := funext fun i => Fin.elim0 i
    subst G
    have he : z = fun i => cohomologyMap X.hom (q i) (α i) (z i) := funext fun i => Fin.elim0 i
    rw [← he]
    exact cohomologyMap_apply_id (foldProduct X 0).hom (∑ i, q i) _
  | succ n ih =>
    let w (i : Fin (n+1)) := cohomologyMap X.hom (q i) (α i) (z i)
    rw [foldCohomologyIso_succ_symm_tprod X F q hFQ hF z,
      foldCohomologyIso_succ_symm_tprod X G q hGQ hG w]
    rw [cohomologyMap_foldHeadTail_symm_tmul X F G q α hFQ hGQ hF hG]
    rw [ih _ _ _ _ (fun i => hFQ i.succ) (fun i => hGQ i.succ) (fun i => hF i.succ)
      (fun i => hG i.succ) (fun i => z i.succ)]

/-- The Künneth identification commutes with the external product of factor maps. -/
theorem foldCohomologyIso_comp_map {n : ℕ}
    (F G : Fin n → X.left.Modules) (q : Fin n → ℕ) (α : ∀ i, F i ⟶ G i)
    (hFQ : ∀ i, (F i).IsQuasicoherent) (hGQ : ∀ i, (G i).IsQuasicoherent)
    (hF : ∀ i j, j ≠ q i → IsZero (cohomologyK X.hom (F i) j))
    (hG : ∀ i j, j ≠ q i → IsZero (cohomologyK X.hom (G i) j)) :
    (foldCohomologyIso X G q hGQ hG).toLinearMap ∘ₗ
        (cohomologyMap (foldProduct X n).hom (∑ i, q i) (foldMap X α)).hom =
      PiTensorProduct.map (fun i => (cohomologyMap X.hom (q i) (α i)).hom) ∘ₗ
        (foldCohomologyIso X F q hFQ hF).toLinearMap := by
  let E := foldCohomologyIso X F q hFQ hF
  let Gmap := foldCohomologyIso X G q hGQ hG
  let T := PiTensorProduct.map (fun i => (cohomologyMap X.hom (q i) (α i)).hom)
  have h : (Gmap.toLinearMap ∘ₗ
      (cohomologyMap (foldProduct X n).hom (∑ i, q i) (foldMap X α)).hom) ∘ₗ
        E.symm.toLinearMap = T := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro z
    change Gmap (cohomologyMap (foldProduct X n).hom (∑ i, q i) (foldMap X α)
      (E.symm (tprod k z))) = T (tprod k z)
    rw [cohomologyMap_foldIso_symm_tprod X F G q α hFQ hGQ hF hG]
    exact (Gmap.apply_symm_apply _).trans (PiTensorProduct.map_tprod _ _).symm
  apply LinearMap.ext
  intro x
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
    LinearMap.congr_fun h (E x)

/-- Cohomology commutes with the finite sum in a polynomial expansion. -/
theorem cohomologyMap_sum_hom {I : Type*} {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    (q : ℕ) {F G : Z.Modules} (s : Finset I) (m : I → (F ⟶ G)) :
    (cohomologyMap f q (∑ i ∈ s, m i)).hom = ∑ i ∈ s, (cohomologyMap f q (m i)).hom := by
  let E := _root_.SheafOfModules.evaluation Z.ringCatSheaf (op ⊤)
  let A := E.rightDerived q
  let V := ModuleCat.restrictScalars (structureRingHom f)
  let _ : Preadditive Z.Modules := inferInstanceAs (Preadditive (_root_.SheafOfModules Z.ringCatSheaf))
  let _ : A.Additive := (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives E).additive q
  let _ : V.Additive := ⟨by intros; rfl⟩
  have h₁ := A.map_sum m s
  have h₂ := V.map_sum (fun i => A.map (m i)) s
  exact (congrArg ModuleCat.Hom.hom ((congrArg V.map h₁).trans h₂)).trans (ModuleCat.hom_sum _ _)

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.foldCohomology_isZero
#print axioms SemaevGeometry.StacksProduct.foldCohomologyIso

#print axioms SemaevGeometry.StacksProduct.foldCohomologyIso_comp_map
#print axioms SemaevGeometry.StacksProduct.cohomologyMap_sum_hom
