module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.CechComparison.OverlapRing
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjVeroneseIso
public import SemaevOpenGluing
public import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Basic
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# The two abscissa charts form the projective line

Both standard affine charts are polynomial rings. Their coordinates are
reciprocal in the Laurent ring on the overlap.
-/

public noncomputable section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization TopologicalSpace
open Stacks.SymmetricAway Stacks.ProjectiveSpace.CechComparison MvPolynomial

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

/-- The coordinate other than `X₁` on the finite chart is `X₀`. -/
@[expose, instance_reducible] def uniqueOtherFinTwo : Unique {j : Fin 2 // j ≠ (1 : Fin 2)} where
  default := ⟨0, by decide⟩
  uniq j := by
    apply Subtype.ext
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · rfl
    · exact absurd rfl hj

attribute [local instance] uniqueOtherFinTwo

/-- The degree-zero localization at `X₁` is the affine coordinate ring in `X₀ / X₁`. -/
@[expose] def infinityChartRingEquiv : chartRing R (1 : Fin 2) ≃ₐ[R] Polynomial R :=
  (chartAlgEquiv (R := R) (1 : Fin 2)).symm.trans
    (MvPolynomial.uniqueAlgEquiv R {j : Fin 2 // j ≠ (1 : Fin 2)})

private def infinityParam : chartRing R (1 : Fin 2) :=
  mkChart (1 : Fin 2) 1 (X 0) (X_mem_homogeneousSubmodule_one 0)

private theorem infinityChartRingEquiv_param : infinityChartRingEquiv R (infinityParam R) = Polynomial.X := by
  have hX : chartAlgEquiv (R := R) (1 : Fin 2) (X (R := R) (⟨0, by decide⟩ : {j : Fin 2 // j ≠ (1 : Fin 2)})) = infinityParam R := by
    rw [chartAlgEquiv_apply, toChart_X]
    rfl
  rw [infinityChartRingEquiv, AlgEquiv.trans_apply, ← hX, AlgEquiv.symm_apply_apply]
  exact MvPolynomial.eval₂_X _ _ _

/-- The finite abscissa is the fraction `X₀ / X₁`. -/
theorem infinityChartRingEquiv_X0_div_X1 :
    infinityChartRingEquiv R
      (mkChart (R := R) (1 : Fin 2) 1 (X 0) (X_mem_homogeneousSubmodule_one 0)) =
      Polynomial.X := infinityChartRingEquiv_param R

private abbrev grading := homogeneousSubmodule (Fin 2) R
private abbrev overlapX : MvPolynomial (Fin 2) R := X 0 * X 1

private def finiteToOverlap : chartRing R (0 : Fin 2) →+* overlapRing R :=
  awayMap (grading R) (X_mem_homogeneousSubmodule_one (1 : Fin 2)) (show overlapX R = _ from rfl)

private def infinityToOverlap : chartRing R (1 : Fin 2) →+* overlapRing R :=
  awayMap (grading R) (X_mem_homogeneousSubmodule_one (0 : Fin 2)) (show overlapX R = _ from mul_comm _ _)

private theorem reciprocalCoordinates :
    finiteToOverlap R (overlapParam R) * infinityToOverlap R (infinityParam R) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
  simp only [finiteToOverlap, infinityToOverlap, overlapParam, infinityParam, mkChart, awayMap_mk,
    Away.val_mk, pow_one, Localization.mk_mul]
  rw [Localization.mk_eq_mk']
  let t : Submonoid.powers (overlapX R) := ⟨overlapX R, ⟨1, pow_one _⟩⟩
  change IsLocalization.mk' (Localization.Away (overlapX R))
    (X 1 * X 1 * (X 0 * X 0)) (t*t) = 1
  have h : (X 1 * X 1 * (X 0 * X 0) : MvPolynomial (Fin 2) R) = (t*t).val := by
    change _ = (X 0 * X 1) * (X 0 * X 1)
    ring
  rw [h, IsLocalization.mk'_self']

private theorem finiteOverlapRestriction :
    (overlapAlgEquivLaurent R).toRingHom.comp (finiteToOverlap R) =
      (Polynomial.toLaurent (R := R)).comp (chartRingAlgEquivPolynomial R).toRingHom := by
  have heq : (overlapRestrict R).toRingHom = finiteToOverlap R :=
    Stacks.Veronese.degreeZeroRingMap_eq_awayMap_of_mul (grading R) (X 0) (X 1) (overlapX R)
      Nat.one_pos Nat.one_pos Nat.two_pos (X_mem_homogeneousSubmodule_one 0)
      (X_mem_homogeneousSubmodule_one 1) (mul_X_mem_homogeneousSubmodule_two R) rfl (basicOpen_mul_X_le R)
  rw [← heq]
  apply RingHom.ext
  intro t
  change overlapRingEquivLaurent R (algebraMap (chartRing R 0) (overlapRing R) t) =
    Polynomial.toLaurent (chartRingAlgEquivPolynomial R t)
  have := isLocalizationAway_overlapParam R
  rw [overlapRingEquivLaurent, IsLocalization.ringEquivOfRingEquiv_eq,
    LaurentPolynomial.algebraMap_eq_toLaurent]
  rfl

private theorem finiteParam_laurent : overlapAlgEquivLaurent R (finiteToOverlap R (overlapParam R)) =
    LaurentPolynomial.T 1 := by
  have eq := RingHom.congr_fun (finiteOverlapRestriction R) (overlapParam R)
  change overlapAlgEquivLaurent R (finiteToOverlap R (overlapParam R)) =
    Polynomial.toLaurent (chartRingAlgEquivPolynomial R (overlapParam R)) at eq
  simpa only [chartRingAlgEquivPolynomial_overlapParam, Polynomial.toLaurent_X] using eq

private theorem infinityToOverlap_constant (c : R) :
    infinityToOverlap R (algebraMap R (chartRing R 1) c) = algebraMap R (overlapRing R) c := by
  unfold infinityToOverlap
  change awayMap _ _ _ (fromZeroRingHom (grading R) _ (algebraMap R (grading R 0) c)) =
    fromZeroRingHom (grading R) _ (algebraMap R (grading R 0) c)
  rw [awayMap_fromZeroRingHom]

private theorem infinityParam_laurent : overlapAlgEquivLaurent R (infinityToOverlap R (infinityParam R)) =
    LaurentPolynomial.T (-1) := by
  have h := congrArg (overlapAlgEquivLaurent R) (reciprocalCoordinates R)
  rw [map_mul, map_one, finiteParam_laurent] at h
  calc
    _ = LaurentPolynomial.T (-1) *
        (LaurentPolynomial.T 1 * overlapAlgEquivLaurent R (infinityToOverlap R (infinityParam R))) := by
      rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
    _ = _ := by rw [h, mul_one]

private theorem infinityOverlapRestriction :
    (overlapAlgEquivLaurent R).toRingHom.comp (infinityToOverlap R) =
      ((LaurentPolynomial.invert (R := R)).toRingHom.comp (Polynomial.toLaurent (R := R))).comp
        (infinityChartRingEquiv R).toRingHom := by
  let l := (overlapAlgEquivLaurent R).toRingHom.comp (infinityToOverlap R)
  let r := (LaurentPolynomial.invert (R := R)).toRingHom.comp (Polynomial.toLaurent (R := R))
  let e := infinityChartRingEquiv R
  have he : l.comp e.symm.toRingHom = r := by
    apply Polynomial.ringHom_ext
    · intro c
      have hc : e.symm (Polynomial.C c) = algebraMap R (chartRing R 1) c :=
        e.symm.commutes c
      change overlapAlgEquivLaurent R (infinityToOverlap R (e.symm (Polynomial.C c))) =
        LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C c))
      rw [hc, infinityToOverlap_constant, AlgEquiv.commutes, Polynomial.toLaurent_C,
        LaurentPolynomial.invert_C]
      exact (LaurentPolynomial.C_eq_algebraMap c).symm
    · have hx : e.symm Polynomial.X = infinityParam R :=
        e.symm_apply_eq.mpr (infinityChartRingEquiv_param R).symm
      change overlapAlgEquivLaurent R (infinityToOverlap R (e.symm Polynomial.X)) =
        LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X)
      rw [hx, infinityParam_laurent, Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
  apply RingHom.ext
  intro t
  have h := RingHom.congr_fun he (e t)
  change l (e.symm (e t)) = r (e t) at h
  change l t = r (e t)
  simpa only [AlgEquiv.symm_apply_apply] using h

private abbrev projectiveLine : Scheme.{u} := AlgebraicGeometry.Proj (grading R)

/-- The finite abscissa chart. -/
@[expose] def finiteP1Chart :
    Spec (.of (Polynomial R)) ⟶ AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 2) R) :=
  Spec.map (CommRingCat.ofHom (infinityChartRingEquiv R).toRingHom) ≫
    Proj.awayι (homogeneousSubmodule (Fin 2) R) (X 1) (X_mem_homogeneousSubmodule_one 1) Nat.one_pos

/-- The reciprocal abscissa chart. -/
@[expose] def infinityP1Chart :
    Spec (.of (Polynomial R)) ⟶ AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 2) R) :=
  Spec.map (CommRingCat.ofHom (chartRingAlgEquivPolynomial R).toRingHom) ≫
    Proj.awayι (homogeneousSubmodule (Fin 2) R) (X 0) (X_mem_homogeneousSubmodule_one 0) Nat.one_pos

private def overlapP1Chart : Spec (.of (LaurentPolynomial R)) ⟶ projectiveLine R :=
  Spec.map (CommRingCat.ofHom ((LaurentPolynomial.invert (R := R)).toRingHom.comp
    (overlapAlgEquivLaurent R).toRingHom)) ≫
    Proj.awayι (grading R) (overlapX R) (mul_X_mem_homogeneousSubmodule_two R) Nat.two_pos

private instance : IsIso (CommRingCat.ofHom (infinityChartRingEquiv R).toRingHom) :=
  inferInstanceAs (IsIso (infinityChartRingEquiv R).toRingEquiv.toCommRingCatIso.hom)

private instance : IsIso (CommRingCat.ofHom (chartRingAlgEquivPolynomial R).toRingHom) :=
  inferInstanceAs (IsIso (chartRingAlgEquivPolynomial R).toRingEquiv.toCommRingCatIso.hom)

private instance : IsIso (CommRingCat.ofHom ((LaurentPolynomial.invert (R := R)).toRingHom.comp
    (overlapAlgEquivLaurent R).toRingHom)) := by
  change IsIso (((overlapAlgEquivLaurent R).trans LaurentPolynomial.invert).toRingEquiv.toCommRingCatIso.hom)
  infer_instance

private instance : IsOpenImmersion (overlapP1Chart R) := by
  unfold overlapP1Chart
  infer_instance

instance finiteP1Chart_isOpenImmersion : IsOpenImmersion (finiteP1Chart R) := by
  unfold finiteP1Chart
  infer_instance

instance infinityP1Chart_isOpenImmersion : IsOpenImmersion (infinityP1Chart R) := by
  unfold infinityP1Chart
  infer_instance

/-- The finite chart covers the standard open where `X₁` is invertible. -/
theorem finiteP1Chart_range :
    (finiteP1Chart R).opensRange = Proj.basicOpen (homogeneousSubmodule (Fin 2) R) (X 1) := by
  unfold finiteP1Chart
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

/-- The reciprocal chart covers the standard open where `X₀` is invertible. -/
theorem infinityP1Chart_range :
    (infinityP1Chart R).opensRange = Proj.basicOpen (homogeneousSubmodule (Fin 2) R) (X 0) := by
  unfold infinityP1Chart
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

private theorem overlapP1Chart_range : (overlapP1Chart R).opensRange = Proj.basicOpen (grading R) (overlapX R) := by
  unfold overlapP1Chart
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

private theorem finiteOverlapRestriction' :
    ((LaurentPolynomial.invert (R := R)).toRingHom.comp (overlapAlgEquivLaurent R).toRingHom).comp
      (infinityToOverlap R) = (Polynomial.toLaurent (R := R)).comp (infinityChartRingEquiv R).toRingHom := by
  apply RingHom.ext
  intro t
  change LaurentPolynomial.invert ((overlapAlgEquivLaurent R) (infinityToOverlap R t)) = _
  have eq := RingHom.congr_fun (infinityOverlapRestriction R) t
  change (overlapAlgEquivLaurent R) (infinityToOverlap R t) =
    LaurentPolynomial.invert (Polynomial.toLaurent (infinityChartRingEquiv R t)) at eq
  rw [eq]
  exact LaurentPolynomial.involutive_invert _

private theorem infinityOverlapRestriction' :
    ((LaurentPolynomial.invert (R := R)).toRingHom.comp (overlapAlgEquivLaurent R).toRingHom).comp
      (finiteToOverlap R) =
    ((LaurentPolynomial.invert (R := R)).toRingHom.comp (Polynomial.toLaurent (R := R))).comp
      (chartRingAlgEquivPolynomial R).toRingHom := by
  rw [RingHom.comp_assoc, finiteOverlapRestriction, RingHom.comp_assoc]

private theorem finite_comp_overlap : lineOverlapFinite R ≫ finiteP1Chart R = overlapP1Chart R := by
  unfold lineOverlapFinite finiteP1Chart overlapP1Chart
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← finiteOverlapRestriction',
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  unfold infinityToOverlap
  rw [Proj.SpecMap_awayMap_awayι]

private theorem infinity_comp_overlap : lineOverlapInfinity R ≫ infinityP1Chart R = overlapP1Chart R := by
  unfold lineOverlapInfinity lineOverlapFinite infinityP1Chart overlapP1Chart
  have invEq : (LaurentPolynomial.invert (R := R)).toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (LaurentPolynomial.invert (R := R)).toRingHom := rfl
  rw [invEq]
  simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [← infinityOverlapRestriction', CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc]
  unfold finiteToOverlap
  rw [Proj.SpecMap_awayMap_awayι]

private theorem chart_preimage_overlap {U L M Y : Scheme.{u}} (f : U ⟶ L) (l : L ⟶ Y)
    (r : M ⟶ Y) [IsOpenImmersion l]
    (h : Set.range (f ≫ l) = Set.range l ∩ Set.range r) : l ⁻¹' Set.range r = Set.range f := by
  ext z
  constructor
  · intro hz
    have hin : l z ∈ Set.range (f ≫ l) := h ▸ ⟨⟨z,rfl⟩, hz⟩
    obtain ⟨w, hw⟩ := hin
    exact ⟨w, l.isOpenEmbedding.injective hw⟩
  · rintro ⟨w, rfl⟩
    exact ((h ▸ (show (f ≫ l) w ∈ Set.range (f ≫ l) from ⟨w,rfl⟩)) :
      (f ≫ l) w ∈ Set.range l ∩ Set.range r).2

private theorem comparisonComm : lineOverlapFinite R ≫ finiteP1Chart R =
    lineOverlapInfinity R ≫ infinityP1Chart R :=
  (finite_comp_overlap R).trans (infinity_comp_overlap R).symm

/-- The finite chart is `X₁ ≠ 0`, with affine coordinate `X₀ / X₁`. -/
def gluedLineIsoProjectiveLine : gluedLine R ≅ AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 2) R) := by
  have cover (y : projectiveLine R) : y ∈ Set.range (finiteP1Chart R) ∨ y ∈ Set.range (infinityP1Chart R) := by
    have h := Stacks.ProjectiveSpace.iSup_basicOpen_X_eq_top R (Fin 2)
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (h.symm ▸ (show y ∈ ⊤ from trivial))
    fin_cases i
    · exact Or.inr (by change y ∈ (infinityP1Chart R).opensRange; rwa [infinityP1Chart_range])
    · exact Or.inl (by change y ∈ (finiteP1Chart R).opensRange; rwa [finiteP1Chart_range])
  have h₁ : Set.range (overlapP1Chart R) = Set.range (finiteP1Chart R) ∩ Set.range (infinityP1Chart R) := by
    change ((overlapP1Chart R).opensRange : Set (projectiveLine R)) =
      ↑((finiteP1Chart R).opensRange ⊓ (infinityP1Chart R).opensRange)
    rw [overlapP1Chart_range, finiteP1Chart_range, infinityP1Chart_range, ← Proj.basicOpen_mul]
    simp [overlapX, mul_comm]
  have h₂ : Set.range (overlapP1Chart R) = Set.range (infinityP1Chart R) ∩ Set.range (finiteP1Chart R) :=
    h₁.trans (Set.inter_comm ..)
  have : IsIso (pushout.desc (finiteP1Chart R) (infinityP1Chart R) (comparisonComm R)) :=
    isIso_pushout_desc_of_openCharts (lineOverlapFinite R) (lineOverlapInfinity R)
      (finiteP1Chart R) (infinityP1Chart R) (comparisonComm R) cover
      (chart_preimage_overlap _ _ _ ((congrArg (fun f : Spec (.of (LaurentPolynomial R)) ⟶ projectiveLine R => Set.range f)
        (finite_comp_overlap R)).trans h₁))
      (chart_preimage_overlap _ _ _ ((congrArg (fun f : Spec (.of (LaurentPolynomial R)) ⟶ projectiveLine R => Set.range f)
        (infinity_comp_overlap R)).trans h₂))
  exact asIso (pushout.desc (finiteP1Chart R) (infinityP1Chart R) (comparisonComm R))

/-- The glued-line comparison sends the finite chart to the `X₁` projective chart. -/
@[reassoc] theorem gluedLineIsoProjectiveLine_finite_chart :
    pushout.inl (lineOverlapFinite R) (lineOverlapInfinity R) ≫
      (gluedLineIsoProjectiveLine R).hom = finiteP1Chart R := by
  unfold gluedLineIsoProjectiveLine
  change pushout.inl _ _ ≫ pushout.desc (finiteP1Chart R) (infinityP1Chart R) (comparisonComm R) = _
  exact pushout.inl_desc (finiteP1Chart R) (infinityP1Chart R) (comparisonComm R)

/-- The reciprocal chart has coordinate `X₁ / X₀`. -/
@[reassoc] theorem gluedLineIsoProjectiveLine_infinity_chart :
    pushout.inr (lineOverlapFinite R) (lineOverlapInfinity R) ≫
      (gluedLineIsoProjectiveLine R).hom = infinityP1Chart R := by
  unfold gluedLineIsoProjectiveLine
  change pushout.inr _ _ ≫ pushout.desc (finiteP1Chart R) (infinityP1Chart R) (comparisonComm R) = _
  exact pushout.inr_desc (finiteP1Chart R) (infinityP1Chart R) (comparisonComm R)


/-- The structure map of the polynomial model of the projective line. -/
noncomputable abbrev projectiveLineStructure :
    AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 2) R) ⟶ Spec (.of R) :=
  Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff R 1

private theorem p1Chart_over (i : Fin 2) (e : chartRing R i ≃ₐ[R] Polynomial R) :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Proj.awayι (grading R) (X i) (X_mem_homogeneousSubmodule_one i) Nat.one_pos ≫
        projectiveLineStructure R = Spec.map (CommRingCat.ofHom Polynomial.C) := by
  unfold projectiveLineStructure Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  have ht : (GradedRing.projZeroRingHom' (grading R))
      ((algebraMap R (MvPolynomial (Fin 2) R)) t) = algebraMap R (grading R 0) t := by
    apply Subtype.ext
    exact DirectSum.decompose_of_mem_same _
      ((MvPolynomial.mem_homogeneousSubmodule 0 _).2 (MvPolynomial.isHomogeneous_C _ t))
  change e (algebraMap (grading R 0) (chartRing R i)
    (GradedRing.projZeroRingHom' (grading R) (algebraMap R (MvPolynomial (Fin 2) R) t))) =
      Polynomial.C t
  rw [ht]
  exact e.commutes t

/-- The comparison with projective space respects the maps to the coefficient ring. -/
theorem gluedLineIsoProjectiveLine_structure :
    (gluedLineIsoProjectiveLine R).hom ≫ projectiveLineStructure R = gluedLineStructure R := by
  unfold gluedLineIsoProjectiveLine
  change pushout.desc (finiteP1Chart R) (infinityP1Chart R) (comparisonComm R) ≫
    projectiveLineStructure R = gluedLineStructure R
  apply pushout.hom_ext
  · rw [pushout.inl_desc_assoc, finiteChart_gluedLineStructure, finiteP1Chart]
    exact p1Chart_over R 1 (infinityChartRingEquiv R)
  · rw [pushout.inr_desc_assoc, infinityChart_gluedLineStructure, infinityP1Chart]
    exact p1Chart_over R 0 (chartRingAlgEquivPolynomial R)

/-- The projective line is proper over the coefficient ring. -/
theorem projectiveLineStructure_isProper : IsProper (projectiveLineStructure R) := by
  let e := (Stacks.ProjectiveChart.degreeZeroEquiv R 1).symm
  have h : (GradedRing.projZeroRingHom' (grading R)).comp
      (algebraMap R (MvPolynomial (Fin 2) R)) = e.toRingHom := by
    refine RingHom.ext fun t => Subtype.ext ?_
    change ((DirectSum.decompose (grading R) (MvPolynomial.C t)) 0 :
      MvPolynomial (Fin 2) R) = MvPolynomial.C t
    exact DirectSum.decompose_of_mem_same _
      ((MvPolynomial.mem_homogeneousSubmodule 0 _).2 (MvPolynomial.isHomogeneous_C _ t))
  have : IsIso (CommRingCat.ofHom e.toRingHom) := e.toCommRingCatIso.isIso_hom
  have : Algebra.FiniteType (grading R 0) (MvPolynomial (Fin 2) R) := by
    let f : MvPolynomial (Fin 2) (grading R 0) →ₐ[(grading R 0)] MvPolynomial (Fin 2) R :=
      MvPolynomial.aeval (MvPolynomial.X (R := R))
    apply Algebra.FiniteType.of_surjective f
    intro p
    induction p using MvPolynomial.induction_on with
    | C t =>
      refine ⟨MvPolynomial.C (e t), ?_⟩
      rw [show f (MvPolynomial.C (e t)) = algebraMap (grading R 0) _ (e t) from aeval_C _ _]
      exact rfl
    | add _ _ hp hq =>
      obtain ⟨p, rfl⟩ := hp
      obtain ⟨q, rfl⟩ := hq
      exact ⟨p + q, map_add f _ _⟩
    | mul_X _ i hp =>
      obtain ⟨p, rfl⟩ := hp
      exact ⟨p * MvPolynomial.X i, by simp [f]⟩

  rw [projectiveLineStructure, Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff, h]
  infer_instance

/-- The two-chart presentation of the projective line is proper over the base. -/
theorem gluedLineStructure_isProper : IsProper (gluedLineStructure R) := by
  rw [← gluedLineIsoProjectiveLine_structure]
  let := projectiveLineStructure_isProper R
  infer_instance

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.gluedLineIsoProjectiveLine

#print axioms SemaevGeometry.Abscissa.gluedLineIsoProjectiveLine_structure
#print axioms SemaevGeometry.Abscissa.gluedLineStructure_isProper
