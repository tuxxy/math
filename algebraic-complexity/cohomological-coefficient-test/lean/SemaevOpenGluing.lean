module

public import SemaevAbscissa
public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Comparing two scheme charts with a glued model

If two open immersions cover the target and their intersections are the
prescribed overlap on both charts, the glued comparison is an isomorphism.
-/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

variable {U L M Y : Scheme.{u}} (f : U ⟶ L) (g : U ⟶ M)
  [IsOpenImmersion f] [IsOpenImmersion g] (l : L ⟶ Y) (r : M ⟶ Y)
  [IsOpenImmersion l] [IsOpenImmersion r]

private noncomputable def twoChartCover
    (cover : ∀ y : Y, y ∈ Set.range l ∨ y ∈ Set.range r) : Y.OpenCover where
  I₀ := Bool
  X
    | false => L
    | true => M
  f
    | false => l
    | true => r
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun y => ?_, fun i => ?_⟩
    · rcases cover y with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    · cases i <;> infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from a scheme glued from two opens is an isomorphism
when the target is covered by those charts with the indicated overlap. -/
theorem isIso_pushout_desc_of_openCharts (comm : f ≫ l = g ≫ r)
    (cover : ∀ y : Y, y ∈ Set.range l ∨ y ∈ Set.range r)
    (leftOverlap : l ⁻¹' Set.range r = Set.range f)
    (rightOverlap : r ⁻¹' Set.range l = Set.range g) :
    IsIso (pushout.desc l r comm) := by
  let d := pushout.desc l r comm
  have dl : pushout.inl f g ≫ d = l := pushout.inl_desc _ _ _
  have dr : pushout.inr f g ≫ d = r := pushout.inr_desc _ _ _
  have left : IsPullback (𝟙 L) (pushout.inl f g) l d := by
    apply IsOpenImmersion.isPullback _ _ _ _ (by rw [Category.id_comp, dl])
    apply Opens.ext
    ext x
    change d x ∈ Set.range l ↔ x ∈ Set.range (pushout.inl f g)
    constructor
    · rintro ⟨y, hy⟩
      rcases pushout_charts_cover f g x with h | ⟨z, rfl⟩
      · exact h
      · rw [← Scheme.Hom.comp_apply, dr] at hy
        have hz : z ∈ Set.range g := by
          rw [← rightOverlap]
          exact ⟨y, hy⟩
        obtain ⟨u, rfl⟩ := hz
        exact ⟨f u, pushout_condition_apply f g u⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, by rw [← Scheme.Hom.comp_apply, dl]⟩
  have right : IsPullback (𝟙 M) (pushout.inr f g) r d := by
    apply IsOpenImmersion.isPullback _ _ _ _ (by rw [Category.id_comp, dr])
    apply Opens.ext
    ext x
    change d x ∈ Set.range r ↔ x ∈ Set.range (pushout.inr f g)
    constructor
    · rintro ⟨y, hy⟩
      rcases pushout_charts_cover f g x with ⟨z, rfl⟩ | h
      · rw [← Scheme.Hom.comp_apply, dl] at hy
        have hz : z ∈ Set.range f := by
          rw [← leftOverlap]
          exact ⟨y, hy⟩
        obtain ⟨u, rfl⟩ := hz
        exact ⟨g u, (pushout_condition_apply f g u).symm⟩
      · exact h
    · rintro ⟨x, rfl⟩
      exact ⟨x, by rw [← Scheme.Hom.comp_apply, dr]⟩
  apply IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme)
    (twoChartCover l r cover)
  intro i
  cases i
  · change IsIso (pullback.snd d l)
    rw [← left.flip.isoPullback_inv_snd]
    infer_instance
  · change IsIso (pullback.snd d r)
    rw [← right.flip.isoPullback_inv_snd]
    infer_instance

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.isIso_pushout_desc_of_openCharts
