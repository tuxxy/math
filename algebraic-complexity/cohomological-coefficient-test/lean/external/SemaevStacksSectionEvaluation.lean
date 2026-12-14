module

public import SemaevStacksSectionPullback
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections

/-! Compatibility of pullback and point evaluation for a section given as a map. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u

attribute [local instance] strictModules

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation of the pulled-back section vanishes precisely when evaluation
along the composite vanishes. -/
theorem pullbackSectionHom_eval_top_eq_zero_iff {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Modules) (s : 𝟙_ Z.Modules ⟶ L) :
    let M := (Scheme.Modules.pullback g).obj L
    pullbackGlobalSections f M ((M.unitHomEquiv (pullbackSectionHom g L s)).eval (op ⊤)) = 0 ↔
      pullbackGlobalSections (f ≫ g) L ((L.unitHomEquiv s).eval (op ⊤)) = 0 := by
  dsimp only
  rw [pullbackSectionHom_eval_top, ← SectionsEqualizer.pullbackGlobalSections_comp f g L]
  let e := (Scheme.Modules.pullbackComp f g).app L
  constructor
  · intro zero
    rw [zero, map_zero]
  · intro zero
    let v := pullbackGlobalSections f ((Scheme.Modules.pullback g).obj L)
      (pullbackGlobalSections g L ((L.unitHomEquiv s).eval (op ⊤)))
    change e.hom.app ⊤ v = 0 at zero
    have identity : e.inv.app ⊤ (e.hom.app ⊤ v) = v :=
      (ConcreteCategory.congr_hom
        (congrArg (fun t => Scheme.Modules.Hom.app t ⊤) e.hom_inv_id) v).trans
          (CategoryTheory.id_apply v)
    simpa only [zero, map_zero] using identity.symm

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.pullbackSectionHom_eval_top_eq_zero_iff
