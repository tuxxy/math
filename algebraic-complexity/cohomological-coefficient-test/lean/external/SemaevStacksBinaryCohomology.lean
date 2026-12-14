module

public import SemaevStacksProductSections
public import StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.KunnethFormula
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen
public import StacksFrontier.Topology.Sheaves.Cohomology.Locality.CohomologyVanishesLocally

/-! Naturality and concentration for the binary cohomology of an external tensor product. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CechKunneth Stacks.Cech.Hypercohomology Stacks.Tag01VSPullbackTensor
open scoped TensorProduct DirectSum

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace SemaevGeometry.StacksProduct

variable {k : Type u} [Field k]

/-- The map on cohomology of a morphism of coefficient sheaves over the field. -/
@[expose] def cohomologyMap {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (p : ℕ)
    {F G : Z.Modules} (α : F ⟶ G) : cohomologyK f F p ⟶ cohomologyK f G p :=
  (ModuleCat.restrictScalars (structureRingHom f)).map
    (((_root_.SheafOfModules.evaluation Z.ringCatSheaf (op ⊤)).rightDerived p).map α)

set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
private theorem injective_of_Hfunctor {Z : Scheme.{u}} {F G : Z.Modules}
    (p : ℕ) (α : F ⟶ G)
    (h : Function.Injective ((Hfunctor Z.ringCatSheaf ⊤ p).map α)) :
    Function.Injective (((_root_.SheafOfModules.evaluation
      Z.ringCatSheaf (op ⊤)).rightDerived p).map α) := by
  let E := Stacks.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso Z.ringCatSheaf (⊤ : Z.Opens) p
  let D := ((_root_.SheafOfModules.evaluation Z.ringCatSheaf (op ⊤)).rightDerived p)
  let U := forget₂ (ModuleCat.{u} (Z.ringCatSheaf.obj.obj (op ⊤))) AddCommGrpCat.{u}
  let : Mono ((Hfunctor Z.ringCatSheaf ⊤ p).map α) :=
    (AddCommGrpCat.mono_iff_injective _).mpr h
  have hR : Mono (E.hom.app F ≫ (Hfunctor Z.ringCatSheaf ⊤ p).map α) := inferInstance
  have hL : Mono ((D ⋙ U).map α ≫ E.hom.app G) := (E.hom.naturality α).symm ▸ hR
  let : Mono (U.map (D.map α)) :=
    @mono_of_mono _ _ _ _ _ _ _ hL
  exact (ModuleCat.mono_iff_injective _).mp (U.mono_of_mono_map inferInstance)

/-- Injectivity of abelian-group cohomology transfers to the coefficient field action. -/
theorem injective_cohomologyMap_of_Hfunctor {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (p : ℕ)
    {F G : Z.Modules} (α : F ⟶ G)
    (h : Function.Injective ((Hfunctor Z.ringCatSheaf ⊤ p).map α)) :
    Function.Injective (cohomologyMap f p α) :=
  injective_of_Hfunctor p α h

private def sectionsKMap {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    {F G : Z.Modules} (α : F ⟶ G) :
    sectionsK Z (structureRingHom f) F ⟶ sectionsK Z (structureRingHom f) G :=
  Functor.whiskerRight
    ((PresheafOfModules.forgetToPresheafModuleCat (op ⊤) (Limits.isTerminalTop).op).map α.val)
    (ModuleCat.restrictScalars (structureRingHom f))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cohomologyMap_Hmk {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    {I : Type u} (U : I → Z.Opens) (hU : ⊤ = ⨆ i, U i) {F G : Z.Modules} (α : F ⟶ G)
    {p : ℕ} (hF hG) (c : Cochain (sectionsK Z (structureRingHom f) F) U p)
    (hc : d _ U p c = 0) :
    cohomologyMap f p α (cechEquiv Z (structureRingHom f) F U hU p hF (Hmk _ U c hc)) =
      cechEquiv Z (structureRingHom f) G U hU p hG
        (Hmk _ U (mapCochain U (sectionsKMap f α) p c) (by
          rw [← mapCochain_d, hc, map_zero])) := by
  let E := Stacks.DerivedIndexing.rightDerivedIso (Stacks.Cohomology.sectionsFunctor Z ⊤) p
  let z := classK Z (structureRingHom f) F U hU c hc
  have h := ConcreteCategory.congr_hom (E.inv.naturality α) z
  change ((E.app G).inv).hom
      (hypercohomologyMap Z.sheaf (singlePlusMapAt Z.sheaf α 0) (p : ℤ) z) =
    (((Stacks.Cohomology.sectionsFunctor Z ⊤).rightDerived p).map α).hom
      ((E.app F).inv.hom z) at h
  have hc' : d _ U p (mapCochain U (sectionsKMap f α) p c) = 0 := by
    rw [← mapCochain_d, hc, map_zero]
  change (((Stacks.Cohomology.sectionsFunctor Z ⊤).rightDerived p).map α).hom
      ((E.app F).inv.hom z) =
    (E.app G).inv.hom (classK Z (structureRingHom f) G U hU
      (mapCochain U (sectionsKMap f α) p c) hc')
  rw [← h]
  exact congrArg (E.app G).inv.hom
    (hypercohomologyMap_cechCocycleClassAt U hU 0 α c
      ((d_sectionsK Z (structureRingHom f) F U c).symm.trans hc))

variable {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  (CX : FiniteAffineCover X) (CY : FiniteAffineCover Y)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  [IsAffineHom (pullback.diagonal (terminal.from Y))]

omit [IsAffineHom (pullback.diagonal (terminal.from X))]
  [IsAffineHom (pullback.diagonal (terminal.from Y))] in
private theorem boxCup_map {F F' : X.Modules} {G G' : Y.Modules}
    (α : F ⟶ F') (β : G ⟶ G') {n : ℕ} (pq : Idx n)
    (c : Cochain (sectionsK X (structureRingHom f) F) CX.U pq.1.1)
    (e : Cochain (sectionsK Y (structureRingHom g) G) CY.U pq.1.2) :
    mapCochain ((boxOpen f g).obj ∘ prodCover CX.U CY.U)
      (sectionsKMap (pullback.fst f g ≫ f) (boxHom f g α β)) n
      (boxCup f g CX CY F G pq c e) =
      boxCup f g CX CY F' G' pq
        (mapCochain CX.U (sectionsKMap f α) pq.1.1 c)
        (mapCochain CY.U (sectionsKMap g β) pq.1.2 e) := by
  funext σ
  rw [mapCochain_apply, boxCup_apply, boxCup_apply]
  exact boxHom_externalTensorSection f g α β _ _ _ _ _

/-- The cohomology map of two external factors preserves pure Künneth components. -/
theorem cohomologyMap_kunnethPure {F F' : X.Modules} {G G' : Y.Modules}
    [F.IsQuasicoherent] [F'.IsQuasicoherent] [G.IsQuasicoherent] [G'.IsQuasicoherent]
    (α : F ⟶ F') (β : G ⟶ G') {n : ℕ} (pq : Idx n)
    (a : cohomologyK f F pq.1.1) (b : cohomologyK g G pq.1.2) :
    cohomologyMap (pullback.fst f g ≫ f) n (boxHom f g α β)
      ((kunnethIsoOfCovers f g CX CY F G n).symm (DirectSum.lof k (Idx n)
        (fun uv => cohomologyK f F uv.1.1 ⊗[k] cohomologyK g G uv.1.2) pq (a ⊗ₜ[k] b))) =
      (kunnethIsoOfCovers f g CX CY F' G' n).symm (DirectSum.lof k (Idx n)
        (fun uv => cohomologyK f F' uv.1.1 ⊗[k] cohomologyK g G' uv.1.2) pq
        (cohomologyMap f pq.1.1 α a ⊗ₜ[k] cohomologyMap g pq.1.2 β b)) := by
  obtain ⟨c0, rfl⟩ := (cechEquivX f CX F pq.1.1).surjective a
  obtain ⟨e0, rfl⟩ := (cechEquivX g CY G pq.1.2).surjective b
  obtain ⟨c, hc, rfl⟩ := Hmk_surjective _ _ c0
  obtain ⟨e, he, rfl⟩ := Hmk_surjective _ _ e0
  let c' := mapCochain CX.U (sectionsKMap f α) pq.1.1 c
  let e' := mapCochain CY.U (sectionsKMap g β) pq.1.2 e
  have hc' : d _ CX.U pq.1.1 c' = 0 := by simp only [c', ← mapCochain_d, hc, map_zero]
  have he' : d _ CY.U pq.1.2 e' = 0 := by simp only [e', ← mapCochain_d, he, map_zero]
  have hX : cohomologyMap f pq.1.1 α (cechEquivX f CX F pq.1.1 (Hmk _ _ c hc)) =
      cechEquivX f CX F' pq.1.1 (Hmk _ _ c' hc') :=
    cohomologyMap_Hmk f CX.U CX.iSup_eq α _ _ c hc
  have hY : cohomologyMap g pq.1.2 β (cechEquivX g CY G pq.1.2 (Hmk _ _ e he)) =
      cechEquivX g CY G' pq.1.2 (Hmk _ _ e' he') :=
    cohomologyMap_Hmk g CY.U CY.iSup_eq β _ _ e he
  rw [hX, hY, kunnethIsoOfCovers_symm_lof_tmul, kunnethIsoOfCovers_symm_lof_tmul]
  let U := (boxOpen f g).obj ∘ prodCover CX.U CY.U
  let hU := iSup_boxOpen_prodCover f g CX.U CY.U CX.iSup_eq CY.iSup_eq
  have targetCech := bijective_cechClass_of_isAffineOpen (pullback f g) U hU
    (externalTensorProduct f g F' G') (fun _ σ => isAffineOpen_inter_boxOpen_prodCover f g CX CY σ) n
  refine (cohomologyMap_Hmk (pullback.fst f g ≫ f) U hU (boxHom f g α β)
    _ targetCech _ (d_boxCup f g CX CY F G pq hc he)).trans ?_
  apply congrArg (cechEquivProd f g CX CY F' G' n)
  exact Hmk_congr _ _ (boxCup_map f g CX CY α β pq c e) _ _

private theorem subsingleton_tensor_of_left {U V : Type u}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [Subsingleton U] :
    Subsingleton (U ⊗[k] V) := by
  have h : LinearMap.id (R := k) (M := U ⊗[k] V) = 0 :=
    TensorProduct.ext' fun x y => by
      change x ⊗ₜ[k] y = 0
      rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
  exact ⟨fun x y => (LinearMap.congr_fun h x).trans (LinearMap.congr_fun h y).symm⟩

private theorem subsingleton_tensor_of_right {U V : Type u}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [Subsingleton V] :
    Subsingleton (U ⊗[k] V) := by
  let : Subsingleton (V ⊗[k] U) := subsingleton_tensor_of_left
  exact (TensorProduct.comm k U V).injective.subsingleton

include CX CY in
/-- Cohomology of the external tensor product is concentrated in the sum of the two degrees. -/
theorem isZero_binaryCohomology {F : X.Modules} {G : Y.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (p q n : ℕ)
    (hF : ∀ i, i ≠ p → IsZero (cohomologyK f F i))
    (hG : ∀ j, j ≠ q → IsZero (cohomologyK g G j)) (hn : n ≠ p+q) :
    IsZero (cohomologyK (pullback.fst f g ≫ f) (externalTensorProduct f g F G) n) := by
  let _ : ∀ i : Idx n, Subsingleton (cohomologyK f F i.1.1 ⊗[k] cohomologyK g G i.1.2) := fun i => by
    by_cases h : i.1.1 = p
    · have hj : i.1.2 ≠ q := fun e => hn (i.2.symm.trans (congrArg₂ Nat.add h e))
      let : Subsingleton (cohomologyK g G i.1.2) := ModuleCat.isZero_iff_subsingleton.mp (hG _ hj)
      exact subsingleton_tensor_of_right
    · let : Subsingleton (cohomologyK f F i.1.1) := ModuleCat.isZero_iff_subsingleton.mp (hF _ h)
      exact subsingleton_tensor_of_left
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (kunnethIsoOfCovers f g CX CY F G n).injective.subsingleton

private def isolatedComponentEquiv {I : Type v} [DecidableEq I]
    (M : I → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    (selected : I) (h : ∀ i, i ≠ selected → Subsingleton (M i)) :
    (⨁ i, M i) ≃ₗ[k] M selected :=
  LinearEquiv.ofLinearMap (DirectSum.component k I M selected)
    (DirectSum.lof k I M selected) (DirectSum.component_comp_lof_same k (M := M) selected) (by
      apply DirectSum.linearMap_ext k
      intro i
      ext x
      by_cases hi : i = selected
      · subst i
        simp [DirectSum.component.lof_self]
      · let := h i hi
        rw [Subsingleton.elim x 0, map_zero, map_zero])

private theorem isolatedComponentEquiv_symm_apply {I : Type v} [DecidableEq I]
    (M : I → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    (selected : I) (h : ∀ i, i ≠ selected → Subsingleton (M i)) (x : M selected) :
    (isolatedComponentEquiv (k := k) M selected h).symm x = DirectSum.lof k I M selected x :=
  rfl


private abbrev bidegree (p q : ℕ) : Idx (p+q) := ⟨(p,q), rfl⟩

omit [IsAffineHom (pullback.diagonal (terminal.from X))]
  [IsAffineHom (pullback.diagonal (terminal.from Y))] in
private theorem subsingleton_other_bidegree {F : X.Modules} {G : Y.Modules} {p q : ℕ}
    (hF : ∀ i, i ≠ p → IsZero (cohomologyK f F i))
    (hG : ∀ j, j ≠ q → IsZero (cohomologyK g G j))
    (i : Idx (p+q)) (hi : i ≠ bidegree p q) :
    Subsingleton (cohomologyK f F i.1.1 ⊗[k] cohomologyK g G i.1.2) := by
  by_cases h : i.1.1 = p
  · have h' : i.1.2 ≠ q := fun e => hi (Subtype.ext (Prod.ext h e))
    let : Subsingleton (cohomologyK g G i.1.2) := ModuleCat.isZero_iff_subsingleton.mp (hG _ h')
    exact subsingleton_tensor_of_right
  · let : Subsingleton (cohomologyK f F i.1.1) := ModuleCat.isZero_iff_subsingleton.mp (hF _ h)
    exact subsingleton_tensor_of_left

/-- The Künneth identification when only the `(p,q)` bidegree contributes. -/
def binaryCohomologyIso {F : X.Modules} {G : Y.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (p q : ℕ)
    (hF : ∀ i, i ≠ p → IsZero (cohomologyK f F i))
    (hG : ∀ j, j ≠ q → IsZero (cohomologyK g G j)) :
    cohomologyK (pullback.fst f g ≫ f) (externalTensorProduct f g F G) (p+q) ≃ₗ[k]
      cohomologyK f F p ⊗[k] cohomologyK g G q :=
  (kunnethIsoOfCovers f g CX CY F G (p+q)).trans
    (isolatedComponentEquiv
      (fun i : Idx (p+q) => ↥(cohomologyK f F i.1.1) ⊗[k] ↥(cohomologyK g G i.1.2))
      (bidegree p q) (subsingleton_other_bidegree f g hF hG))

/-- Product maps on the only contributing bidegree, expressed on the inverse Künneth map. -/
theorem cohomologyMap_binaryIso_symm_apply {F F' : X.Modules} {G G' : Y.Modules}
    [F.IsQuasicoherent] [F'.IsQuasicoherent] [G.IsQuasicoherent] [G'.IsQuasicoherent]
    (α : F ⟶ F') (β : G ⟶ G') (p q : ℕ)
    (hF : ∀ i, i ≠ p → IsZero (cohomologyK f F i))
    (hF' : ∀ i, i ≠ p → IsZero (cohomologyK f F' i))
    (hG : ∀ j, j ≠ q → IsZero (cohomologyK g G j))
    (hG' : ∀ j, j ≠ q → IsZero (cohomologyK g G' j))
    (z : cohomologyK f F p ⊗[k] cohomologyK g G q) :
    cohomologyMap (pullback.fst f g ≫ f) (p+q) (boxHom f g α β)
      ((binaryCohomologyIso f g CX CY p q hF hG).symm z) =
      (binaryCohomologyIso f g CX CY p q hF' hG').symm
        (TensorProduct.map (cohomologyMap f p α).hom (cohomologyMap g q β).hom z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [binaryCohomologyIso, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      isolatedComponentEquiv_symm_apply, TensorProduct.map_tmul]
    exact cohomologyMap_kunnethPure f g CX CY α β (bidegree p q) a b
  | add u v hu hv => simp only [map_add, hu, hv]

/-- Under the single-bidegree Künneth identification, a box map is the tensor of the factor maps. -/
theorem cohomologyMap_binaryIso {F F' : X.Modules} {G G' : Y.Modules}
    [F.IsQuasicoherent] [F'.IsQuasicoherent] [G.IsQuasicoherent] [G'.IsQuasicoherent]
    (α : F ⟶ F') (β : G ⟶ G') (p q : ℕ)
    (hF : ∀ i, i ≠ p → IsZero (cohomologyK f F i))
    (hF' : ∀ i, i ≠ p → IsZero (cohomologyK f F' i))
    (hG : ∀ j, j ≠ q → IsZero (cohomologyK g G j))
    (hG' : ∀ j, j ≠ q → IsZero (cohomologyK g G' j)) :
    (binaryCohomologyIso f g CX CY p q hF' hG').toLinearMap ∘ₗ
        (cohomologyMap (pullback.fst f g ≫ f) (p+q) (boxHom f g α β)).hom =
      TensorProduct.map (cohomologyMap f p α).hom (cohomologyMap g q β).hom ∘ₗ
        (binaryCohomologyIso f g CX CY p q hF hG).toLinearMap := by
  let E := binaryCohomologyIso f g CX CY p q hF hG
  let E' := binaryCohomologyIso f g CX CY p q hF' hG'
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := E.symm.surjective z
  have h := cohomologyMap_binaryIso_symm_apply f g CX CY α β p q hF hF' hG hG' w
  change E' (cohomologyMap (pullback.fst f g ≫ f) (p+q) (boxHom f g α β) (E.symm w)) =
    TensorProduct.map (cohomologyMap f p α).hom (cohomologyMap g q β).hom (E (E.symm w))
  rw [h, E'.apply_symm_apply, E.apply_symm_apply]

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.cohomologyMap_kunnethPure
#print axioms SemaevGeometry.StacksProduct.isZero_binaryCohomology

#print axioms SemaevGeometry.StacksProduct.cohomologyMap_binaryIso
