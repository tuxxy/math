module

public import SemaevStacksCurveGeometry
public import SemaevStacksCurveOriginLocal
public import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.EquationsBaseChange
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.IdealSheafComap

/-! The inverse image of the infinity point under the abscissa map is
the Cartier divisor twice the origin. -/

public noncomputable section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K]

private abbrev infinityLineChart (K : Type u) [Field K] :
    Spec (CommRingCat.of (Polynomial K)) ⟶ gluedLine K :=
  pushout.inr (lineOverlapFinite K) (lineOverlapInfinity K)

/-- The ideal sheaf of the point at infinity on the glued line. -/
abbrev lineInfinityIdeal (K : Type u) [Field K] : (gluedLine K).IdealSheafData :=
  (lineInfinityRationalPoint (K := K)).ker

private theorem lineInfinity_isClosedImmersion :
    IsClosedImmersion (lineInfinityRationalPoint (K := K)) := by
  let : IsProper (gluedLineStructure K) := gluedLineStructure_isProper K
  have : IsClosedImmersion (lineInfinityRationalPoint (K := K) ≫ gluedLineStructure K) := by
    rw [lineInfinityRationalPoint_over]
    infer_instance
  exact IsClosedImmersion.of_comp _ (gluedLineStructure K)

private theorem lineInfinityIdeal_comap :
    (lineInfinityIdeal K).comap (infinityLineChart K) =
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))).ker := by
  let f := lineInfinityRationalPoint (K := K)
  let j := infinityLineChart K
  let e := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
  let : IsClosedImmersion f := lineInfinity_isClosedImmersion
  have h : IsPullback e (𝟙 _) j f :=
    IsPullback.of_vert_isIso_mono ⟨by rw [Category.id_comp]; rfl⟩
  change f.ker.comap j = e.ker
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion f j,
    ← Scheme.Hom.ker_comp_of_isIso h.isoPullback.hom, h.isoPullback_hom_fst]

private theorem ker_eval_zero :
    RingHom.ker (Polynomial.evalRingHom (0 : K)) = Ideal.span {Polynomial.X} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
    Polynomial.coeff_zero_eq_eval_zero]
  rfl

private theorem specMap_comap_ideal {A B : CommRingCat.{u}} (f : A ⟶ B) (I : Ideal A) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso A).inv.hom I)).comap
        (Spec.map f) =
      Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso B).inv.hom
        (Ideal.map f.hom I)) := by
  have h : (Scheme.ΓSpecIso A).inv ≫ (Spec.map f).appTop =
      f ≫ (Scheme.ΓSpecIso B).inv := by
    apply (cancel_mono (Scheme.ΓSpecIso B).hom).mp
    simp only [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [Stacks.IdealSheaf.comap_ofIdealTop, Ideal.map_map, Ideal.map_map,
    ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, h]

private theorem abscissa_infinity_comap_origin (a b : K)
    [IsSeparated (gluedCurveStructure a b)] :
    ((lineInfinityIdeal K).comap (abscissaProjection a b)).comap (originChartToCurve a b) =
      ((originIdeal a b) ^ 2).comap (originChartToCurve a b) := by
  let B := CommRingCat.of (QuarticOriginOpen a b)
  let f : CommRingCat.of (Polynomial K) ⟶ B := CommRingCat.ofHom
    ((algebraMap (AbscissaChart (infinityEquation a b)) (QuarticOriginOpen a b)).comp
      (AdjoinRoot.of (Polynomial.X^2 - Polynomial.C (infinityEquation a b))))
  rw [← Scheme.IdealSheafData.comap_comp, originChartToCurve_abscissaProjection]
  change (lineInfinityIdeal K).comap (Spec.map f ≫ infinityLineChart K) = _
  rw [Scheme.IdealSheafData.comap_comp, lineInfinityIdeal_comap,
    Scheme.ker_of_isAffine, ker_appTop_specMap, CommRingCat.hom_ofHom, ker_eval_zero,
    specMap_comap_ideal]
  rw [Scheme.IdealSheafData.comap_pow_of_isOpenImmersion, originIdeal_comap,
    Scheme.ker_of_isAffine, ker_appTop_specMap]
  simp only [CommRingCat.hom_ofHom, ker_originEvalOnQuarticOpen]
  have hp (I : Ideal B) :
      (Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso B).inv.hom I)) ^ 2 =
        Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso B).inv.hom (I ^ 2)) := by
    rw [Ideal.map_pow]
    exact ((Scheme.IdealSheafData.equivOfIsAffine (X := Spec B)).symm.map_pow _ _).symm
  rw [hp]
  rw [Ideal.map_span, Set.image_singleton]
  have hX : f.hom Polynomial.X =
      algebraMap (AbscissaChart (infinityEquation a b)) (QuarticOriginOpen a b)
        (axis (infinityEquation a b)) := by
    rw [axis_eq_algebraMap, AdjoinRoot.algebraMap_eq]
    rfl
  rw [hX]
  exact congrArg (fun I : Ideal B =>
    Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso B).inv.hom I))
    (quarticOpen_axisIdeal_eq_square a b)

private theorem comap_eq_top_off_support {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) (h : ∀ x : X, f x ∉ (I.support : Set Y)) :
    I.comap f = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  apply SetLike.coe_injective
  change (f ⁻¹' (I.support : Set Y)) = ∅
  exact Set.eq_empty_iff_forall_notMem.mpr h

private theorem abscissa_infinity_support (a b : K) [IsSeparated (gluedCurveStructure a b)] :
    (((lineInfinityIdeal K).comap (abscissaProjection a b)).support : Set (gluedCurve a b)) =
      (((originIdeal a b)^2).support : Set (gluedCurve a b)) := by
  let : IsClosedImmersion (lineInfinityRationalPoint (K := K)) := lineInfinity_isClosedImmersion
  let : IsClosedImmersion (originRationalPoint a b) := originRationalPoint_isClosedImmersion a b
  rw [Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.support_pow _ 2 (by decide)]
  change (abscissaProjection a b) ⁻¹' (lineInfinityRationalPoint (K := K)).ker.support =
    ((originRationalPoint a b).ker.support : Set (gluedCurve a b))
  rw [Scheme.Hom.support_ker, (lineInfinityRationalPoint (K := K)).isClosedEmbedding.isClosed_range.closure_eq,
    Scheme.Hom.support_ker, (originRationalPoint a b).isClosedEmbedding.isClosed_range.closure_eq]
  exact abscissaProjection_preimage_lineInfinity a b

/-- The pullback ideal of infinity is exactly the square of the origin ideal. -/
theorem abscissa_comap_lineInfinityIdeal (a b : K) :
    (lineInfinityIdeal K).comap (abscissaProjection a b) = (originIdeal a b)^2 := by
  let : IsProper (gluedCurveStructure a b) := gluedCurveStructure_isProper a b
  let Z : Bool → Scheme.{u}
    | false => Spec (CommRingCat.of (AbscissaChart (finiteEquation a b)))
    | true => Spec (CommRingCat.of (QuarticOriginOpen a b))
  let charts : ∀ i, Z i ⟶ gluedCurve a b
    | false => pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b)
    | true => originChartToCurve a b
  let : ∀ i, IsAffine (Z i) := fun i => by cases i <;> dsimp [Z] <;> infer_instance
  let : ∀ i, IsOpenImmersion (charts i) := fun i => by cases i <;> dsimp [charts] <;> infer_instance
  refine Scheme.IdealSheafData.eq_of_comap_eq_of_iUnion_range_eq_univ charts ?_ ?_
  · apply Set.eq_univ_of_forall
    intro p
    rcases finite_origin_cover a b p with hp | hp
    · exact Set.mem_iUnion.mpr ⟨false, hp⟩
    · exact Set.mem_iUnion.mpr ⟨true, hp⟩
  · intro i
    cases i with
    | true => exact abscissa_infinity_comap_origin a b
    | false =>
      let : IsClosedImmersion (originRationalPoint a b) := originRationalPoint_isClosedImmersion a b
      have h (x : Z false) : charts false x ∉
          (((originIdeal a b)^2).support : Set (gluedCurve a b)) := by
        rw [Scheme.IdealSheafData.support_pow _ 2 (by decide)]
        change charts false x ∉ ((originRationalPoint a b).ker.support : Set (gluedCurve a b))
        rw [Scheme.Hom.support_ker, (originRationalPoint a b).isClosedEmbedding.isClosed_range.closure_eq]
        rintro ⟨y, hy⟩
        have hy' := congrArg (fun p : gluedCurve a b => abscissaProjection a b p) hy
        change (originRationalPoint a b ≫ abscissaProjection a b) y =
          (charts false ≫ abscissaProjection a b) x at hy'
        change _ = (pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b) ≫ _) x at hy'
        rw [originRationalPoint_abscissaProjection, finiteChart_abscissaProjection] at hy'
        rw [Subsingleton.elim y (IsLocalRing.closedPoint K)] at hy'
        exact lineInfinityRationalPoint_notMem_finite (K := K)
          ⟨chartProjection (finiteEquation a b) x, hy'.symm⟩
      have h' (x : Z false) : charts false x ∉
          (((lineInfinityIdeal K).comap (abscissaProjection a b)).support : Set (gluedCurve a b)) :=
        abscissa_infinity_support a b ▸ h x
      rw [comap_eq_top_off_support _ _ h', comap_eq_top_off_support _ _ h]

/-- The abscissa projection to the polynomial model of the projective line. -/
@[expose]
def abscissaToProjectiveLine (a b : K) :
    gluedCurve a b ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) :=
  abscissaProjection a b ≫ (gluedLineIsoProjectiveLine K).hom

@[reassoc, simp]
theorem abscissaToProjectiveLine_over (a b : K) :
    abscissaToProjectiveLine a b ≫ projectiveLineStructure K = gluedCurveStructure a b := by
  rw [abscissaToProjectiveLine, Category.assoc, gluedLineIsoProjectiveLine_structure,
    gluedCurveStructure_eq]

/-- The projective abscissa morphism as a map over the coefficient field. -/
@[expose]
def abscissaProjectiveOver (a b : K) :
    Over.mk (gluedCurveStructure a b) ⟶ Over.mk (projectiveLineStructure K) :=
  Over.homMk (abscissaToProjectiveLine a b) (abscissaToProjectiveLine_over a b)

@[simp]
theorem abscissaProjectiveOver_left (a b : K) :
    (abscissaProjectiveOver a b).left = abscissaToProjectiveLine a b := rfl

/-- In the polynomial model the inverse image of the infinity point is again twice the origin. -/
theorem abscissa_comap_projectiveInfinityIdeal (a b : K) :
    ((lineInfinityRationalPoint (K := K) ≫ (gluedLineIsoProjectiveLine K).hom).ker).comap
      (abscissaToProjectiveLine a b) = (originIdeal a b)^2 := by
  let g := lineInfinityRationalPoint (K := K)
  let i := (gluedLineIsoProjectiveLine K).hom
  let : IsClosedImmersion g := lineInfinity_isClosedImmersion
  let : IsClosedImmersion (g ≫ i) := inferInstance
  have sq : IsPullback g (𝟙 _) i (g ≫ i) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  have h : (g ≫ i).ker.comap i = g.ker := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (g ≫ i) i,
      ← Scheme.Hom.ker_comp_of_isIso sq.isoPullback.hom, sq.isoPullback_hom_fst]
  change (g ≫ i).ker.comap (abscissaProjection a b ≫ i) = _
  rw [Scheme.IdealSheafData.comap_comp, h]
  exact abscissa_comap_lineInfinityIdeal a b

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.abscissa_comap_lineInfinityIdeal
#print axioms SemaevGeometry.Abscissa.abscissa_comap_projectiveInfinityIdeal
