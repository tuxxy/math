module

public import SemaevStacksBoxMonoidal

/-! The value of a pure external section on an open. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open CategoryTheory.Functor.LaxMonoidal
open Stacks.Tag01VSPullbackTensor Stacks.PullbackTensorCoherence
open Stacks.SheafOfModules.TensorStalkRingedSpace

universe u

namespace SemaevGeometry.StacksProduct


attribute [local instance] strictModules

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem inv_pullbackUnitComparison_app_one {X Z : Scheme.{u}} (f : Z ⟶ X)
    (U : X.Opens) (W : Z.Opens) (hW : W ≤ f ⁻¹ᵁ U) :
    (pullbackUnitComparisonInv f).val.app (op W)
        (oneSec Z.toRingedSpace (op W)) =
      ((Scheme.Modules.pullback f).obj (𝟙_ X.Modules)).presheaf.map (homOfLE hW).op
        (modulesPullbackUnit f (𝟙_ X.Modules) U (oneSec X.toRingedSpace (op U))) := by
  let comp := pullbackUnitComparison f.toLRSHom.toShHom
  let _ : IsIso comp := isIso_pullbackUnitComparison f.toLRSHom.toShHom
  let s := modulesPullbackUnit f (𝟙_ X.Modules) U (oneSec X.toRingedSpace (op U))
  let sn := ((Scheme.Modules.pullback f).obj (𝟙_ X.Modules)).presheaf.map (homOfLE hW).op s
  have cmp : comp.val.app (op W) sn = oneSec Z.toRingedSpace (op W) := by
    have q := homApp_presheaf_map comp (homOfLE hW) s
    change comp.val.app (op W) sn = _
    refine q.trans ?_
    have atU : Scheme.Modules.Hom.app comp (f ⁻¹ᵁ U) s =
        oneSec Z.toRingedSpace (op (f ⁻¹ᵁ U)) :=
      pullbackUnitComparison_oneSec f.toLRSHom.toShHom (op U)
    let res := (𝟙_ Z.Modules).presheaf.map (homOfLE hW).op
    refine (congrArg (fun x => res x) atU).trans ?_
    exact (Z.ringCatSheaf.obj.map (homOfLE hW).op).hom.map_one
  change (inv comp).val.app (op W) (oneSec Z.toRingedSpace (op W)) = sn
  exact (congrArg (fun x => (inv comp).val.app (op W) x) cmp.symm).trans
    (inv_val_app_apply comp (op W) sn)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem leftUnitor_inv_one {Z : Scheme.{u}} (U : Z.Opens) :
    (λ_ (𝟙_ Z.Modules)).inv.val.app (op U) (oneSec Z.toRingedSpace (op U)) =
      tmul Z.toRingedSpace (𝟙_ Z.Modules) (𝟙_ Z.Modules) (op U)
        (oneSec Z.toRingedSpace (op U)) (oneSec Z.toRingedSpace (op U)) := by
  let C := 𝟙_ Z.Modules
  let r := oneSec Z.toRingedSpace (op U)
  let t := tmul Z.toRingedSpace C C (op U) r r
  have eval : (λ_ C).hom.val.app (op U) t = r :=
    (leftUnitor_hom_tmul (Z := Z.toRingedSpace) (B := C) (op U) r r).trans (one_smul _ _)
  exact (congrArg (fun x => (λ_ C).inv.val.app (op U) x) eval.symm).trans
    (Stacks.SheafOfModules.inv_val_app_hom_val_app (λ_ C) (op U) t)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A product section from the monoidal structure has the usual pure tensor of values. -/
theorem boxSectionHom_app_one {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    {L : X.Modules} {M : Y.Modules} (a : 𝟙_ X.Modules ⟶ L) (b : 𝟙_ Y.Modules ⟶ M)
    (U : X.Opens) (V : Y.Opens) (W : (pullback f g).Opens)
    (hU : W ≤ pullback.fst f g ⁻¹ᵁ U) (hV : W ≤ pullback.snd f g ⁻¹ᵁ V) :
    (boxSectionHom f g a b).val.app (op W) (oneSec (pullback f g).toRingedSpace (op W)) =
      externalTensorSection f g L M (a.val.app (op U) (oneSec X.toRingedSpace (op U)))
        (b.val.app (op V) (oneSec Y.toRingedSpace (op V))) W hU hV := by
  rw [boxSectionHom_eq, _root_.SheafOfModules.comp_val_app_apply,
    _root_.SheafOfModules.comp_val_app_apply, leftUnitor_inv_one]
  let Z := pullback f g
  let r := oneSec Z.toRingedSpace (op W)
  let l := pullbackUnitComparisonInv (pullback.fst f g)
  let m := pullbackUnitComparisonInv (pullback.snd f g)
  let B := ((Scheme.Modules.pullback (pullback.fst f g)).obj (𝟙_ X.Modules))
  let C := ((Scheme.Modules.pullback (pullback.snd f g)).obj (𝟙_ Y.Modules))
  let read := fun x : (B ⊗ C).val.obj (op W) => (boxHom f g a b).val.app (op W) x
  have h := tensorHom_tmul (Z := Z.toRingedSpace) l m (op W) r r
  refine (congrArg read h).trans ?_
  refine (congrArg read (congrArg₂ (tmul Z.toRingedSpace B C (op W))
    (inv_pullbackUnitComparison_app_one (pullback.fst f g) U W hU)
    (inv_pullbackUnitComparison_app_one (pullback.snd f g) V W hV))).trans ?_
  exact boxHom_externalTensorSection f g a b (oneSec X.toRingedSpace (op U))
    (oneSec Y.toRingedSpace (op V)) W hU hV

end SemaevGeometry.StacksProduct


#print axioms SemaevGeometry.StacksProduct.boxSectionHom_app_one
