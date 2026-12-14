module

public import SemaevStacksCohomology
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Comp
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Trace through a factor of multiplication

The unit for a composite factors through the unit for each map adjoining
the target. If an integer matrix map commutes with its adjugate, the rank
of their composite can therefore be used for the cohomology transfer.
-/

public section

namespace SemaevGeometry.StacksCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.RingedSpace Stacks.Morphisms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The unit for a composition factors through the unit of the second morphism. -/
@[reassoc]
theorem structure_unit_comp {W X Y : Scheme.{u}} (g : W ⟶ X) (f : X ⟶ Y) :
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward f).map
        (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) ≫
      (Scheme.Modules.pushforwardComp g f).hom.app (SheafOfModules.unit W.ringCatSheaf) =
    SheafOfModules.unitToPushforwardObjUnit (g ≫ f).toRingCatSheafHom := by
  ext U
  change (g.app (f ⁻¹ᵁ U.unop)).hom ((f.app U.unop).hom 1) = ((g ≫ f).app U.unop).hom 1
  simp only [map_one]

/-- A split structure unit for `g ≫ f` splits the structure unit for `f`. -/
theorem structure_unit_split_of_comp {W X Y : Scheme.{u}} (g : W ⟶ X) (f : X ⟶ Y)
    {e : ℕ} [IsFiniteLocallyFreeOfRank (g ≫ f) e] (rankUnit : Γ(Y, (⊤ : Y.Opens))ˣ)
    (rankEq : (rankUnit : Γ(Y, (⊤ : Y.Opens))) = e) :
    ∃ ρ : (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      SheafOfModules.unit Y.ringCatSheaf,
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫ ρ = 𝟙 _ := by
  obtain ⟨ρ, hρ⟩ := structure_unit_split_of_finiteLocallyFree (g ≫ f) e rankUnit rankEq
  refine ⟨(Scheme.Modules.pushforward f).map
      (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) ≫
    (Scheme.Modules.pushforwardComp g f).hom.app (SheafOfModules.unit W.ringCatSheaf) ≫ ρ, ?_⟩
  exact (structure_unit_comp_assoc g f ρ).trans hρ

/-- For commuting endomorphisms, an invertible-rank composite supplies a
split cohomology transfer along either factor. This applies to the matrix
map and its adjugate once their composite multiplication is finite locally free. -/
theorem isZero_Hgroup_of_commuting_factor_pullback {X : Scheme.{u}} (f g : X ⟶ X)
    (commute : f ≫ g = g ≫ f) [IsSeparated g] {e : ℕ}
    [IsFiniteLocallyFreeOfRank (g ≫ f) e] (rankUnit : Γ(X, (⊤ : X.Opens))ˣ)
    (rankEq : (rankUnit : Γ(X, (⊤ : X.Opens))) = e)
    (L : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X L] (q : ℕ)
    (upstairs : IsZero (Hgroup X.ringCatSheaf ⊤ q ((Scheme.Modules.pullback f).obj L))) :
    IsZero (Hgroup X.ringCatSheaf ⊤ q L) := by
  have hFinite := ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation (g ≫ f)).mp
    (IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (g ≫ f) e)).1
  have : IsFinite (f ≫ g) := commute.symm ▸ hFinite
  have : IsFinite f := IsFinite.of_comp f g
  have : Stacks.SheafOfModules.IsInvertible X.toRingedSpace.sheaf.obj
      (structureRingSheaf X.toRingedSpace).property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr inv
  have : L.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  have : ((Scheme.Modules.pullback f).obj L).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback f L
  obtain ⟨ρ, hρ⟩ := structure_unit_split_of_comp g f rankUnit rankEq
  exact isZero_Hgroup_of_affine_structure_retract f L _ ρ hρ q upstairs

end SemaevGeometry.StacksCohomology

#print axioms SemaevGeometry.StacksCohomology.structure_unit_comp
#print axioms SemaevGeometry.StacksCohomology.isZero_Hgroup_of_commuting_factor_pullback
