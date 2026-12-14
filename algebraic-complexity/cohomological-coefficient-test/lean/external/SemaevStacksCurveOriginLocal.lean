module

public import SemaevCurveIntegral
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections

/-! The origin of the concrete abscissa cover is an effective Cartier divisor
cut out locally by the ordinate. -/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

variable {K : Type u} [Field K]

private theorem regular_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    {a : A} (h : IsRegular a) : IsRegular (e a) :=
  (Commute.isRegular_iff (Commute.all _)).mpr fun y z hyz => e.symm.injective <|
    h.left (by simpa only [map_mul, e.symm_apply_apply] using congrArg e.symm hyz)

theorem ker_appTop_specMap {R T : CommRingCat.{u}} (f : R ⟶ T) :
    RingHom.ker (Spec.map f).appTop.hom =
      Ideal.map (Scheme.ΓSpecIso R).inv.hom (RingHom.ker f.hom) := by
  rw [← RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso T).commRingCatIsoToRingEquiv]
  change RingHom.ker (((Spec.map f).appTop ≫ (Scheme.ΓSpecIso T).hom).hom) = _
  rw [Scheme.ΓSpecIso_naturality, CommRingCat.hom_comp, ← RingHom.comap_ker]
  exact (Ideal.map_comap_of_equiv
    (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv).symm

noncomputable abbrev originIdeal (a b : K) := (originRationalPoint a b).ker

theorem originIdeal_comap (a b : K) [IsSeparated (gluedCurveStructure a b)] :
    (originIdeal a b).comap (originChartToCurve a b) =
      (Spec.map (CommRingCat.ofHom (originEvalOnQuarticOpen a b))).ker := by
  let f := originRationalPoint a b
  let j := originChartToCurve a b
  let g := Spec.map (CommRingCat.ofHom (originEvalOnQuarticOpen a b))
  let : IsClosedImmersion f := originRationalPoint_isClosedImmersion a b
  have hsq : IsPullback g (𝟙 _) j f :=
    IsPullback.of_vert_isIso_mono ⟨by simpa using originRationalPoint_factors_through_quarticOpen a b⟩
  change f.ker.comap j = g.ker
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion f j,
    ← Scheme.Hom.ker_comp_of_isIso hsq.isoPullback.hom, hsq.isoPullback_hom_fst]

theorem originIdeal_isEffectiveCartier (a b : K) [IsSeparated (gluedCurveStructure a b)] :
    Stacks.Divisors.IsEffectiveCartierDivisor (originIdeal a b) := by
  let f := originRationalPoint a b
  let j := originChartToCurve a b
  let B := CommRingCat.of (QuarticOriginOpen a b)
  let g := Spec.map (CommRingCat.ofHom (originEvalOnQuarticOpen a b))
  let : IsClosedImmersion f := originRationalPoint_isClosedImmersion a b
  let W : (Spec B).affineOpens := ⟨⊤, isAffineOpen_top (Spec B)⟩
  let V : (gluedCurve a b).affineOpens := ⟨j ''ᵁ (W : (Spec B).Opens), W.2.image_of_isOpenImmersion j⟩
  let e := (j.appIso (W : (Spec B).Opens))
  let v : B := algebraMap _ _ (ordinate (infinityEquation a b))
  let s : Γ(Spec B, ⊤) := (Scheme.ΓSpecIso B).inv v
  have hs : IsRegular s :=
    regular_ringEquiv (Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv
      (quarticOriginOpen_ordinate_isRegular a b)
  have hW : g.ker.ideal W = Ideal.span {s} := by
    change g.ker.ideal ⟨⊤, isAffineOpen_top (Spec B)⟩ = _
    rw [Scheme.ker_of_isAffine]
    have h := ker_appTop_specMap
      (CommRingCat.ofHom (originEvalOnQuarticOpen a b))
    change RingHom.ker g.appTop.hom = _ at h
    rw [h, CommRingCat.hom_ofHom, ker_originEvalOnQuarticOpen, Ideal.map_span, Set.image_singleton]
    exact (Scheme.IdealSheafData.equivOfIsAffine (X := Spec B)).apply_symm_apply _
  have hsurj : Function.Surjective e.inv.hom :=
    (ConcreteCategory.bijective_of_isIso e.inv).2
  have hV : (originIdeal a b).ideal V = Ideal.span {e.inv s} := by
    rw [← Ideal.map_comap_of_surjective _ hsurj ((originIdeal a b).ideal V),
      ← Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (originIdeal a b) j W,
      originIdeal_comap, hW, Ideal.map_span, Set.image_singleton]
  have hsupp : ((originIdeal a b).support : Set (gluedCurve a b)) = Set.range f := by
    change ((f.ker.support : Set (gluedCurve a b))) = _
    rw [Scheme.Hom.support_ker, f.isClosedEmbedding.isClosed_range.closure_eq]
  apply Stacks.Divisors.isEffectiveCartierDivisor_of_forall_mem_support
  intro x hx
  change x ∈ ((originIdeal a b).support : Set (gluedCurve a b)) at hx
  rw [hsupp] at hx
  obtain ⟨p, rfl⟩ := hx
  refine ⟨V, e.inv s, ?_, hV,
    isRegular_iff_mem_nonZeroDivisors.mp (regular_ringEquiv
      e.symm.commRingCatIsoToRingEquiv hs)⟩
  have hf : f = g ≫ j := (originRationalPoint_factors_through_quarticOpen a b).symm
  rw [hf]
  exact ⟨g p, trivial, rfl⟩

/-- The origin divisor is a reduced rational point over the coefficient field. -/
theorem originIdeal_structure_isIso (a b : K) [IsSeparated (gluedCurveStructure a b)] :
    IsIso ((originIdeal a b).subschemeι ≫ gluedCurveStructure a b) := by
  let f := originRationalPoint a b
  let π := gluedCurveStructure a b
  let : IsClosedImmersion f := originRationalPoint_isClosedImmersion a b
  have h : f.toImage ≫ ((originIdeal a b).subschemeι ≫ π) = 𝟙 _ := by
    change f.toImage ≫ f.imageι ≫ π = 𝟙 _
    rw [Scheme.Hom.toImage_imageι_assoc]
    exact originRationalPoint_over a b
  let : IsIso (f.toImage ≫ ((originIdeal a b).subschemeι ≫ π)) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left f.toImage ((originIdeal a b).subschemeι ≫ π)

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.originIdeal_isEffectiveCartier
#print axioms SemaevGeometry.Abscissa.originIdeal_structure_isIso
