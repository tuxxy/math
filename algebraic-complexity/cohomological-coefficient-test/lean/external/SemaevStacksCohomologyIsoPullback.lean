module

public import StacksFrontier.AlgebraicGeometry.AffineMorphismCohomology.Normalized
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic
public import Mathlib.Algebra.Category.Grp.EpiMono

/-! The cohomology comparison across a scheme isomorphism, including its effect on
vanishing and injectivity. -/

public section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_pullbackUnit_app {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (M : Y.Modules) : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) := by
  apply Stacks.ClosedImmersion.isIso_unit_app_of_smul_eq_zero f M
  intro U x hx y
  have : IsIso (f.app U) :=
    Scheme.Hom.isIso_app f U (by rw [Scheme.Hom.opensRange_of_isIso]; exact le_top)
  obtain rfl : x = 0 :=
    (ConcreteCategory.bijective_of_isIso (f.app U)).1 (hx.trans (map_zero (f.app U).hom).symm)
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The cohomology comparison along a scheme isomorphism. -/
noncomputable def hgroupIsoPullback {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (M : Y.Modules) [M.IsQuasicoherent] (q : ℕ) :
    Hgroup Y.ringCatSheaf ⊤ q M ≅ Hgroup X.ringCatSheaf ⊤ q ((Scheme.Modules.pullback f).obj M) :=
  let _ := isIso_pullbackUnit_app f M
  ((Hfunctor Y.ringCatSheaf ⊤ q).mapIso (asIso ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M))) ≪≫
    ((Stacks.AffineCohomologyResolution.cohomologyPushforwardIso f q).app
      ⟨(Scheme.Modules.pullback f).obj M,
        Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback f M⟩).symm

/-- Pullback across a scheme isomorphism preserves and reflects cohomology vanishing. -/
theorem isZero_Hgroup_pullback_iso_iff {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (M : Y.Modules) [M.IsQuasicoherent] (q : ℕ) :
    IsZero (Hgroup X.ringCatSheaf ⊤ q ((Scheme.Modules.pullback f).obj M)) ↔
      IsZero (Hgroup Y.ringCatSheaf ⊤ q M) :=
  ⟨fun h => h.of_iso (hgroupIsoPullback f M q), fun h => h.of_iso (hgroupIsoPullback f M q).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Injectivity on cohomology descends along an isomorphism of schemes. -/
theorem injective_Hgroup_map_of_pullback_iso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    {M N : Y.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (h : M ⟶ N) (q : ℕ)
    (injective : Function.Injective
      ((Hfunctor X.ringCatSheaf ⊤ q).map ((Scheme.Modules.pullback f).map h))) :
    Function.Injective ((Hfunctor Y.ringCatSheaf ⊤ q).map h) := by
  let P := Scheme.Modules.pullback f
  let R := Scheme.Modules.pushforward f
  let γ := (Scheme.Modules.pullbackPushforwardAdjunction f).unit
  let HX := Hfunctor X.ringCatSheaf ⊤ q
  let HY := Hfunctor Y.ringCatSheaf ⊤ q
  let qc := SheafOfModules.isQuasicoherent X.ringCatSheaf
  let U : qc.FullSubcategory := ⟨P.obj M,
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback f M⟩
  let V : qc.FullSubcategory := ⟨P.obj N,
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback f N⟩
  let u : U ⟶ V := ObjectProperty.homMk (P.map h)
  let e := Stacks.AffineCohomologyResolution.cohomologyPushforwardIso f q
  let eM := hgroupIsoPullback f M q
  let eN := hgroupIsoPullback f N q
  have unitNaturality : HY.map h ≫ HY.map (γ.app N) =
      HY.map (γ.app M) ≫ HY.map (R.map (P.map h)) := by
    rw [← HY.map_comp, ← HY.map_comp]
    exact congrArg HY.map (γ.naturality h)
  have pushNaturality : HY.map (R.map (P.map h)) ≫ (e.app V).inv =
      (e.app U).inv ≫ HX.map (P.map h) := e.inv.naturality u
  have square : HY.map h ≫ eN.hom = eM.hom ≫ HX.map (P.map h) := by
    change HY.map h ≫ (HY.map (γ.app N) ≫ (e.app V).inv) =
      (HY.map (γ.app M) ≫ (e.app U).inv) ≫ HX.map (P.map h)
    rw [← Category.assoc, unitNaturality, Category.assoc, pushNaturality, Category.assoc]
  intro x y eq
  apply (AddCommGrpCat.mono_iff_injective eM.hom).mp inferInstance
  apply injective
  have hx := ConcreteCategory.congr_hom square x
  have hy := ConcreteCategory.congr_hom square y
  simp only [ConcreteCategory.comp_apply] at hx hy
  exact hx.symm.trans ((congrArg (fun z => eN.hom z) eq).trans hy)

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.injective_Hgroup_map_of_pullback_iso
#print axioms SemaevGeometry.StacksProduct.isZero_Hgroup_pullback_iso_iff
