module

public import SemaevStacksSectionPullback
public import SemaevStacksSectionTensorConvention
public import SemaevStacksCohomologyIsoPullback

/-! Descent of the cohomology multiplication map to the iterated projective product. -/

public section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace

universe u

attribute [local instance] strictModules

set_option backward.isDefEq.respectTransparency false in
/-- Across an isomorphism, a section multiplication map is injective on
cohomology if the corresponding pullback map is injective. The target
comparison is the one used to build the multiplication map on the factors. -/
theorem injective_Hgroup_map_sectionMultiply_of_iso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (M L N : Y.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] (s : 𝟙_ Y.Modules ⟶ L)
    (target : M ⊗ L ≅ N) (q : ℕ)
    (injective : let M' := (Scheme.Modules.pullback f).obj M
      letI : MonoidalCategory X.Modules :=
        Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
      Function.Injective ((Hfunctor X.ringCatSheaf ⊤ q).map
        ((ρ_ M').inv ≫ M' ◁ pullbackSectionHom f L s))) :
    Function.Injective ((Hfunctor Y.ringCatSheaf ⊤ q).map (sectionMultiply M s ≫ target.hom)) := by
  apply injective_Hgroup_map_of_pullback_iso f (sectionMultiply M s ≫ target.hom) q
  rw [map_sectionMultiply_pullback f M L N target s, Functor.map_comp]
  let F := Hfunctor X.ringCatSheaf ⊤ q
  let comparison := pullbackSectionTensorIso f M L N target
  let M' := (Scheme.Modules.pullback f).obj M
  let L' := (Scheme.Modules.pullback f).obj L
  have hinj : Function.Injective (F.map (sectionMultiply M' (pullbackSectionHom f L s))) := by
    rw [sectionMultiply, sectionMultiply_strict_eq_induced X L' M' (pullbackSectionHom f L s)]
    exact injective
  intro x y h
  apply hinj
  exact (AddCommGrpCat.mono_iff_injective (F.map comparison.hom)).mp inferInstance h

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.injective_Hgroup_map_sectionMultiply_of_iso
