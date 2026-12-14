module

public import StacksFrontier.AlgebraicGeometry.ExternalTensorPullback.ComparisonSections

/-! Naturality on the pure sections that enter the product Čech comparison. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Tag01VSPullbackTensor
open scoped TensorProduct

universe u

namespace SemaevGeometry.StacksProduct

/-- The map of external tensor products induced by a pair of coefficient sheaf maps. -/
@[expose] def boxHom {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    {F F' : X.Modules} {G G' : Y.Modules} (α : F ⟶ F') (β : G ⟶ G') :
    externalTensorProduct f g F G ⟶ externalTensorProduct f g F' G' :=
  (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨(pullback f g).presheaf, (pullback f g).IsSheaf⟩)).map
    (X := ((Scheme.Modules.pullback (pullback.fst f g)).obj F,
      (Scheme.Modules.pullback (pullback.snd f g)).obj G))
    (Y := ((Scheme.Modules.pullback (pullback.fst f g)).obj F',
      (Scheme.Modules.pullback (pullback.snd f g)).obj G'))
    ((Scheme.Modules.pullback (pullback.fst f g)).map α,
      (Scheme.Modules.pullback (pullback.snd f g)).map β)

private theorem pullbackUnit_natural {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F F' : Y.Modules} (α : F ⟶ F') (U : Y.Opens) (s : Γ(F, U)) :
    ((Scheme.Modules.pullback f).map α).app (f ⁻¹ᵁ U) (modulesPullbackUnit f F U s) =
      modulesPullbackUnit f F' U (α.app U s) := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  have h := congrArg (fun m : F ⟶ (Scheme.Modules.pushforward f).obj
    ((Scheme.Modules.pullback f).obj F') => m.app U s) (A.unit.naturality α)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Functor.comp_map,
    Scheme.Modules.pushforward_map_app, Functor.id_map] at h
  exact h.symm

/-- Pullback and subsequent restriction carry a morphism's value on a section. -/
private theorem restrict_pullbackUnit_natural {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F F' : Y.Modules} (α : F ⟶ F') (U : Y.Opens) (W : X.Opens)
    (h : W ≤ f ⁻¹ᵁ U) (s : Γ(F, U)) :
    ((Scheme.Modules.pullback f).map α).app W
      (((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE h).op
        (modulesPullbackUnit f F U s)) =
    ((Scheme.Modules.pullback f).obj F').presheaf.map (homOfLE h).op
      (modulesPullbackUnit f F' U (α.app U s)) := by
  exact (homApp_presheaf_map _ _ _).trans
    (congrArg (((Scheme.Modules.pullback f).obj F').presheaf.map (homOfLE h).op)
      (pullbackUnit_natural f α U s))

set_option backward.isDefEq.respectTransparency false in
/-- An external tensor product morphism sends the external product of local sections to the
external product of their images. The sections may be restricted to any common smaller open. -/
theorem boxHom_externalTensorSection {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    {F F' : X.Modules} {G G' : Y.Modules} (α : F ⟶ F') (β : G ⟶ G')
    {U : X.Opens} {V : Y.Opens} (s : Γ(F, U)) (t : Γ(G, V))
    (W : (pullback f g).Opens) (hU : W ≤ pullback.fst f g ⁻¹ᵁ U)
    (hV : W ≤ pullback.snd f g ⁻¹ᵁ V) :
    (boxHom f g α β).app W (externalTensorSection f g F G s t W hU hV) =
      externalTensorSection f g F' G' (α.app U s) (β.app V t) W hU hV := by
  unfold externalTensorSection
  refine (Stacks.RingedSpace.tensorSheaf_map_unit_tmul (pullback f g).toRingedSpace
      ((Scheme.Modules.pullback (pullback.fst f g)).map α)
      ((Scheme.Modules.pullback (pullback.snd f g)).map β) (op W) _ _).trans ?_
  refine congrArg (Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection
    (pullback f g).toRingedSpace _ _ (op W)) ?_
  exact congrArg₂ (TensorProduct.tmul (↑((pullback f g).presheaf.obj (op W))))
    (restrict_pullbackUnit_natural (pullback.fst f g) α U W hU s)
    (restrict_pullbackUnit_natural (pullback.snd f g) β V W hV t)

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.boxHom_externalTensorSection
