module

public import SemaevStacksBoxMonoidal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackUnitTransport
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSections

/-! Pull back the coefficient multiplication map while retaining its section. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open CategoryTheory.Functor.LaxMonoidal Stacks.PullbackTensorCoherence

universe u

attribute [local instance] strictModules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

local instance pullbackWithTensor : (Scheme.Modules.pullback f).Monoidal :=
  pullbackComparisonMonoidal f.toLRSHom.toShHom

/-- Pulling back the product comparison gives the tensor comparison needed
on the categorical product of the projective lines. -/
def pullbackSectionTensorIso (M L N : Y.Modules) (comparison : M ⊗ L ≅ N) :
    (Scheme.Modules.pullback f).obj M ⊗ (Scheme.Modules.pullback f).obj L ≅
      (Scheme.Modules.pullback f).obj N :=
  asIso (μ (Scheme.Modules.pullback f) M L) ≪≫ (Scheme.Modules.pullback f).mapIso comparison

/-- The pulled-back section as a morphism out of the structure sheaf. -/
def pullbackSectionHom (L : Y.Modules) (s : 𝟙_ Y.Modules ⟶ L) :
    𝟙_ X.Modules ⟶ (Scheme.Modules.pullback f).obj L :=
  ε (Scheme.Modules.pullback f) ≫ (Scheme.Modules.pullback f).map s

set_option backward.isDefEq.respectTransparency false in
/-- The comparison carries multiplication by a section to multiplication
by its inverse image. -/
theorem map_sectionMultiply_pullback (M L N : Y.Modules) (comparison : M ⊗ L ≅ N)
    (s : 𝟙_ Y.Modules ⟶ L) :
    (Scheme.Modules.pullback f).map (sectionMultiply M s ≫ comparison.hom) =
      sectionMultiply ((Scheme.Modules.pullback f).obj M) (pullbackSectionHom f L s) ≫
        (pullbackSectionTensorIso f M L N comparison).hom := by
  rw [Functor.map_comp]
  change _ = _ ≫ (μ (Scheme.Modules.pullback f) M L ≫ (Scheme.Modules.pullback f).map comparison.hom)
  rw [← Category.assoc]
  exact congrArg (fun g => g ≫ (Scheme.Modules.pullback f).map comparison.hom)
    (map_sectionMultiply (Scheme.Modules.pullback f) M L s)


set_option backward.isDefEq.respectTransparency false in
/-- The section used by the multiplication comparison is the geometric
pullback on global sections used to evaluate the polynomial. -/
theorem pullbackSectionHom_eval_top (L : Y.Modules) (s : 𝟙_ Y.Modules ⟶ L) :
    (((Scheme.Modules.pullback f).obj L).unitHomEquiv (pullbackSectionHom f L s)).eval (op ⊤) =
      pullbackGlobalSections f L ((L.unitHomEquiv s).eval (op ⊤)) := by
  let t := L.unitHomEquiv s
  have geometric :
      pullbackGlobalSections f L (t.eval (op ⊤)) =
        Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom L (op ⊤) (t.eval (op ⊤)) := by
    let M := (Scheme.Modules.pullback f).obj L
    let v := Stacks.RingedSpace.pullbackUnit f.toLRSHom.toShHom L (op ⊤) (t.eval (op ⊤))
    let T : X.Opensᵒᵖ := op ⊤
    let r : T ⟶ T := (eqToHom (by simp : f ⁻¹ᵁ (⊤ : Y.Opens) = (⊤ : X.Opens))).op
    change M.presheaf.map r v = v
    have maps := congrArg (fun k : T ⟶ T => M.presheaf.map k v) (Subsingleton.elim r (𝟙 T))
    exact maps.trans (ConcreteCategory.congr_hom (M.presheaf.map_id T) v)
  have unit_eq : ε (Scheme.Modules.pullback f) =
      (Stacks.PullbackAlgebra.pullbackUnitIso f.toLRSHom.toShHom).inv :=
    pullbackComparisonMonoidal_epsilon f.toLRSHom.toShHom
  rw [pullbackSectionHom, unit_eq]
  have transported := Stacks.PullbackAlgebra.transportSection_val_top f.toLRSHom.toShHom L t
  unfold Stacks.SheafOfModules.transportSection at transported
  have section_eq : L.unitHomEquiv.symm t = s := L.unitHomEquiv.symm_apply_apply s
  let value (u : 𝟙_ Y.Modules ⟶ L) :=
    (((Scheme.Modules.pullback f).obj L).unitHomEquiv
      ((Stacks.PullbackAlgebra.pullbackUnitIso f.toLRSHom.toShHom).inv ≫
        (Scheme.Modules.pullback f).map u)).eval (op ⊤)
  exact (congrArg value section_eq).symm.trans (transported.trans geometric.symm)

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.map_sectionMultiply_pullback
#print axioms SemaevGeometry.StacksProduct.pullbackSectionHom_eval_top
