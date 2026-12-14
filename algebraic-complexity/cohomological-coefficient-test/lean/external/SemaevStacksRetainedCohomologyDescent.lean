module

public import SemaevStacksRetainedSectionMultiply
public import SemaevStacksRetainedFaceEvaluation
public import SemaevStacksMixedSectionCompatibility
public import SemaevStacksSectionMapDescent

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory SemaevLastFall
open scoped Classical MonoidalCategory
attribute [local instance] strictModules

universe u

set_option backward.isDefEq.respectTransparency false in
theorem retainedSectionMultiply_eq_sectionMultiply
    {R τ : Type u} [Field R] [Fintype τ] {S T : Finset τ} {j : ℕ}
    (p : MvPolynomial τ R) (included : T ⊆ S)
    (axes : Fin j ≃ SliceExterior (S \ T)) (a b d : ℕ) (i : SliceExterior S) :
    let e := retainedCoordinateOrder included axes
    retainedSectionMultiply p included axes a b d i =
      sectionMultiply (foldBox (coefficientLine R) (mixedFactors R e (a+d) b))
        (retainedFaceSectionHom p included axes d i) ≫ (foldMixedTensorIso e a b d).hom :=
  mixedSectionMultiply_eq_sectionMultiply (retainedCoordinateOrder included axes) a b d i
    (p.support.filter (onFrozenSourceFace S T d)).attach
    (fun v => p.coeff v.val) (fun v => retainedMonomialFactors axes v.val)


set_option backward.isDefEq.respectTransparency false in
/-- Descend cohomology injectivity stated for the value of the pulled-back section. -/
theorem injective_Hgroup_map_folded_of_pullback_value {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsIso f] (M L N : Y.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    (s : 𝟙_ Y.Modules ⟶ L) (target : M ⊗ L ≅ N)
    (mul : M ⟶ N) (mapEq : mul = sectionMultiply M s ≫ target.hom)
    {j k : ℕ} (degreeEq : j = k)
    (injective : let M' := (Scheme.Modules.pullback f).obj M
      let L' := (Scheme.Modules.pullback f).obj L
      letI : MonoidalCategory X.Modules :=
        Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
      Function.Injective ((Hfunctor X.ringCatSheaf ⊤ j).map
        ((ρ_ M').inv ≫ M' ◁ L'.unitHomEquiv.symm (L'.unitHomEquiv (pullbackSectionHom f L s))))) :
    Function.Injective ((Hfunctor Y.ringCatSheaf ⊤ k).map mul) := by
  subst k
  subst mul
  apply injective_Hgroup_map_sectionMultiply_of_iso f M L N s target j
  simpa only [Equiv.symm_apply_apply] using injective


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Descend injectivity for a pulled-back retained section to its coefficient map. -/
theorem injective_Hgroup_map_retainedSectionMultiply_of_pullback_value
    {K σ : Type u} [Field K] [Fintype σ] {selected tested : Finset σ} {j : ℕ}
    (p : MvPolynomial σ K) (included : tested ⊆ selected)
    (axes : Fin j ≃ SliceExterior (selected \ tested)) (a b d : ℕ) (i : SliceExterior selected)
    {X : Scheme.{u}} (f : X ⟶ (foldProduct (coefficientLine K) j).left) [IsIso f]
    (sourceQC : (foldBox (coefficientLine K)
      (mixedFactors K (retainedCoordinateOrder included axes) (a+d) b)).IsQuasicoherent)
    (targetQC : (foldBox (coefficientLine K)
      (mixedFactors K (retainedCoordinateOrder included axes) a (b+d))).IsQuasicoherent)
    {q k : ℕ} (degreeEq : q = k)
    (injective :
      let e := retainedCoordinateOrder included axes
      let M := foldBox (coefficientLine K) (mixedFactors K e (a+d) b)
      let L := homogeneousProductTwist K j d
      let M' := (Scheme.Modules.pullback f).obj M
      let L' := (Scheme.Modules.pullback f).obj L
      let s := retainedFaceSectionHom p included axes d i
      letI : MonoidalCategory X.Modules :=
        Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
      Function.Injective ((Hfunctor X.ringCatSheaf ⊤ q).map
        ((ρ_ M').inv ≫ M' ◁ L'.unitHomEquiv.symm (L'.unitHomEquiv (pullbackSectionHom f L s))))) :
    Function.Injective ((Hfunctor (foldProduct (coefficientLine K) j).left.ringCatSheaf ⊤ k).map
      (retainedSectionMultiply p included axes a b d i)) := by
  let e := retainedCoordinateOrder included axes
  let M := foldBox (coefficientLine K) (mixedFactors K e (a+d) b)
  let L := homogeneousProductTwist K j d
  let N := foldBox (coefficientLine K) (mixedFactors K e a (b+d))
  let _ : M.IsQuasicoherent := sourceQC
  let _ : N.IsQuasicoherent := targetQC
  exact injective_Hgroup_map_folded_of_pullback_value f M L N
    (retainedFaceSectionHom p included axes d i) (foldMixedTensorIso e a b d)
    (retainedSectionMultiply p included axes a b d i)
    (retainedSectionMultiply_eq_sectionMultiply p included axes a b d i) degreeEq injective

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.injective_Hgroup_map_retainedSectionMultiply_of_pullback_value
