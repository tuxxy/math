module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import StacksFrontier.Algebra.Homology.RightDerivedDelta
public import StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.Normalized
public import StacksFrontier.AlgebraicGeometry.AmpleGlobalGeneration.Twist
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackInvertible.Basic

/-! Injectivity of section multiplication from vanishing on the zero divisor. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksDivisorInjectivity

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.Cohomology.RightDerivedDelta
open Stacks.SheafOfModules (IsInvertible sheafTensorMonoidal)
open TopologicalSpace

universe u

local instance schemeModulesMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing one degree earlier on the zero scheme gives injectivity of the actual
scheme-cohomology multiplication map induced by the regular section. -/
theorem injective_Hgroup_map_section_mul {X : Scheme.{u}} (L M : X.Modules)
    [hL : IsInvertible X.presheaf X.ringCatSheaf.property L]
    [hM : IsInvertible X.presheaf X.ringCatSheaf.property M]
    (s : L.sections) (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) (q : ℕ)
    (vanishes : let i := (zeroScheme X L (s.eval (op ⊤))).subschemeι
      IsZero (Hgroup (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf ⊤ q
        ((Scheme.Modules.pullback i).obj (M ⊗ L)))) :
    Function.Injective ((Hfunctor X.ringCatSheaf ⊤ (q+1)).map
      ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s)) := by
  let Z := (zeroScheme X L (s.eval (op ⊤))).subscheme
  let i := (zeroScheme X L (s.eval (op ⊤))).subschemeι
  let N := (Scheme.Modules.pullback i).obj (M ⊗ L)
  let f : M ⟶ M ⊗ L := (ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s
  let g : M ⊗ L ⟶ (Scheme.Modules.pushforward i).obj N :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (M ⊗ L)
  obtain ⟨w, h⟩ := shortExact_zeroScheme_twist_of_isRegularSection X L s hs M
  let S := ShortComplex.mk f g w
  let T : X.Modules := M ⊗ L
  let _ : IsInvertible X.presheaf X.ringCatSheaf.property T :=
    Stacks.SheafOfModules.tensorProduct_isInvertible X.presheaf X.ringCatSheaf.property M L
  have invN : IsInvertible Z.presheaf Z.ringCatSheaf.property N :=
    Stacks.RingedSpace.modulePullback_isInvertible i.toLRSHom.toShHom T
  let _ : Stacks.Ample.IsInvertibleModule Z N :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp invN
  let _ : N.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule N
  let Q := secF X.ringCatSheaf ⊤
  let _ : Q.Additive := secFAdditive X.ringCatSheaf ⊤
  have zero : IsZero ((Q.rightDerived q).obj S.X₃) :=
    vanishes.of_iso ((Stacks.AffineCohomologyResolution.cohomologyPushforwardIso i q).app
      ⟨N, inferInstance⟩).symm
  have window := Horseshoe.exact_composableArrows₅ (horseshoe (S := S) h) Q q
  have mono : Mono ((Q.rightDerived (q+1)).map S.f) :=
    ((window.sc 2).exact_iff_mono (zero.eq_of_src _ 0)).1 (window.exact 2)
  exact (AddCommGrpCat.mono_iff_injective _).mp mono

end SemaevGeometry.StacksDivisorInjectivity

#print axioms SemaevGeometry.StacksDivisorInjectivity.injective_Hgroup_map_section_mul
