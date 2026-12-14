module

public import SemaevStacksProjectiveLine
public import StacksFrontier.AlgebraicGeometry.ProjChartKernel.Basic
public import StacksFrontier.AlgebraicGeometry.ProjTwistChain.Sections

/-! The projective point at infinity is the zero scheme of the homogeneous coordinate
`X₁` in the abscissa convention `x = X₀ / X₁`. -/

public noncomputable section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj HomogeneousLocalization
open Stacks.ProjectiveSpace.CechComparison Stacks.SymmetricAway
open Stacks.AlgebraicGeometry.ProjTwistChain

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [Field K]

local notation "𝒢" => homogeneousSubmodule (Fin 2) K
local notation "𝒫" => AlgebraicGeometry.Proj 𝒢

private theorem coord_mem (i : Fin 2) : (X i : MvPolynomial (Fin 2) K) ∈ 𝒢 1 :=
  X_mem_homogeneousSubmodule_one i

private abbrev chart (i : Fin 2) : (𝒫).affineOpens :=
  ⟨Proj.basicOpen 𝒢 (X i), Proj.isAffineOpen_basicOpen _ _ (coord_mem K i) Nat.one_pos⟩

/-- The infinity section on the projective model used for the coefficient test. -/
noncomputable abbrev lineInfinityProjectivePoint : Spec (.of K) ⟶ 𝒫 :=
  lineInfinityRationalPoint ≫ (gluedLineIsoProjectiveLine K).hom

/-- The section of `O(1)` represented by the second homogeneous coordinate. -/
noncomputable abbrev lineInfinitySection :
    Γ(twistingSheafModule 𝒢 1, ⊤) :=
  degreeSection 𝒢 1 ⟨X 1, X_mem_homogeneousSubmodule_one 1⟩

private theorem twist_invertible :
    AlgebraicGeometry.SheafOfModules.IsInvertible (𝒫).sheaf.obj (𝒫).ringCatSheaf.property
      (twistingSheafModule 𝒢 1) :=
  algebraicGeometry_isInvertible_twistingSheaf 𝒢
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 2) K) 1

private theorem infinityPoint_closed :
    IsClosedImmersion (lineInfinityProjectivePoint K) := by
  let : IsProper (gluedLineStructure K) := gluedLineStructure_isProper K
  let : IsClosedImmersion (lineInfinityRationalPoint (K := K) ≫ gluedLineStructure K) := by
    rw [lineInfinityRationalPoint_over]
    infer_instance
  let : IsClosedImmersion (lineInfinityRationalPoint (K := K)) :=
    IsClosedImmersion.of_comp _ (gluedLineStructure K)
  infer_instance

private theorem infinityPoint_notMem_finite (z : Spec (.of K)) :
    lineInfinityProjectivePoint K z ∉ (chart K 1).1 := by
  intro hz
  change lineInfinityProjectivePoint K z ∈ Proj.basicOpen 𝒢 (X 1) at hz
  rw [← finiteP1Chart_range] at hz
  change lineInfinityProjectivePoint K z ∈ Set.range (finiteP1Chart K) at hz
  rw [← gluedLineIsoProjectiveLine_finite_chart] at hz
  obtain ⟨y, hy⟩ := hz
  apply lineInfinityRationalPoint_notMem_finite (K := K)
  refine ⟨y, (gluedLineIsoProjectiveLine K).hom.isOpenEmbedding.injective ?_⟩
  rw [← Subsingleton.elim z (IsLocalRing.closedPoint K)]
  exact hy

private theorem ideal_eq_top_of_disjoint {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) (h : ∀ x ∈ (I.support : Set Y), x ∉ (U.1 : Set Y)) :
    I.ideal U = ⊤ := by
  have himg : (U.2.fromSpec : Spec (.of Γ(Y, U.1)) → Y) ''
      PrimeSpectrum.zeroLocus (I.ideal U : Set Γ(Y, U.1)) = ∅ := by
    rw [U.2.fromSpec_image_zeroLocus]
    exact Set.eq_empty_iff_forall_notMem.mpr
      (fun x hx => h x (I.zeroLocus_inter_subset_supportSet U hx) hx.2)
  exact PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp (Set.image_eq_empty.mp himg)

private theorem infinityPoint_ideal_finite :
    (lineInfinityProjectivePoint K).ker.ideal (chart K 1) = ⊤ := by
  let : IsClosedImmersion (lineInfinityProjectivePoint K) := infinityPoint_closed K
  apply ideal_eq_top_of_disjoint
  intro x hx
  change x ∈ ((lineInfinityProjectivePoint K).ker.support : Set 𝒫) at hx
  rw [Scheme.Hom.support_ker, (lineInfinityProjectivePoint K).isClosedEmbedding.isClosed_range.closure_eq] at hx
  obtain ⟨z, rfl⟩ := hx
  exact infinityPoint_notMem_finite K z

private theorem chartFraction_self :
    chartFraction 𝒢 (coord_mem K 1) 1 ⟨X 1, coord_mem K 1⟩ = 1 := by
  unfold chartFraction
  rw [← map_one (Proj.awayToSection 𝒢 (X 1)).hom]
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_one]
  simpa only [pow_one] using
    (Localization.mk_self (⟨(X 1 : MvPolynomial (Fin 2) K), ⟨1, pow_one _⟩⟩ :
      Submonoid.powers (X 1 : MvPolynomial (Fin 2) K)))

/-- The section is nonzero since it is the standard trivializing section on the finite chart. -/
theorem lineInfinitySection_ne_zero : lineInfinitySection K ≠ 0 := by
  intro hz
  have h := twistTrivialization_restrict_degreeSection 𝒢 (coord_mem K 1) 1
    ⟨X 1, coord_mem K 1⟩
  change twistTrivialization 𝒢 (coord_mem K 1) 1
      ((twistingSheafModule 𝒢 1).presheaf.map
        (homOfLE (le_top : Proj.basicOpen 𝒢 (X 1) ≤ ⊤)).op (lineInfinitySection K)) =
    chartFraction 𝒢 (coord_mem K 1) 1 ⟨X 1, coord_mem K 1⟩ at h
  simp only [hz, map_zero, chartFraction_self] at h
  let chartIso := Proj.basicOpenIsoAway 𝒢 (X 1) (coord_mem K 1) Nat.one_pos
  have hc : (0 : chartRing K (1 : Fin 2)) = 1 := by
    simpa only [map_zero, map_one] using congrArg chartIso.inv.hom h
  exact (zero_ne_one : (0 : Polynomial K) ≠ 1) (by
    simpa only [map_zero, map_one] using congrArg (infinityChartRingEquiv K) hc)

private abbrev recipRing := chartRing K (0 : Fin 2)

private abbrev recipEval : recipRing K →+* K :=
  (Polynomial.evalRingHom 0).comp (chartRingAlgEquivPolynomial K).toRingHom

private theorem recipEval_ker : RingHom.ker (recipEval K) = Ideal.span {overlapParam K} := by
  let e := chartRingAlgEquivPolynomial K
  have hm : Ideal.map e.toRingHom (Ideal.span {overlapParam K}) = Ideal.span {Polynomial.X} := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun a : Polynomial K => Ideal.span {a}) (chartRingAlgEquivPolynomial_overlapParam K)
  change RingHom.ker ((Polynomial.evalRingHom (0 : K)).comp e.toRingHom) = _
  rw [← RingHom.comap_ker, Polynomial.ker_evalRingHom]
  simpa only [sub_zero, Polynomial.C_0, ← hm] using
    (Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := Ideal.span {overlapParam K}))

private theorem infinityPoint_factor :
    lineInfinityProjectivePoint K =
      Spec.map (CommRingCat.ofHom (recipEval K)) ≫
        Proj.awayι 𝒢 (X 0) (coord_mem K 0) Nat.one_pos := by
  rw [lineInfinityProjectivePoint, lineInfinityRationalPoint, Category.assoc,
    gluedLineIsoProjectiveLine_infinity_chart, infinityP1Chart, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private theorem appLE_injective_restriction {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (U : Z.Opens) (h : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ U) (s : Γ(Z, U)) :
    (f.appLE U ⊤ h).hom s = 0 ↔ (f.app U).hom s = 0 := by
  have eq : (⊤ : Y.Opens) = f ⁻¹ᵁ U := (top_le_iff.mp h).symm
  have hi : IsIso (Y.presheaf.map (homOfLE h).op) := by
    have e : homOfLE h = eqToHom eq := Subsingleton.elim _ _
    rw [e]
    infer_instance
  change (Y.presheaf.map (homOfLE h).op).hom ((f.app U).hom s) = 0 ↔ _
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Y.presheaf.map (homOfLE h).op)).1

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem infinityPoint_ideal_reciprocal :
    (lineInfinityProjectivePoint K).ker.ideal (chart K 0) =
      Ideal.span {chartFraction 𝒢 (coord_mem K 0) 1 ⟨X 1, coord_mem K 1⟩} := by
  let u := Proj.awayι 𝒢 (X 0) (coord_mem K 0) Nat.one_pos
  let v := Spec.map (CommRingCat.ofHom (recipEval K))
  let e := Proj.basicOpenIsoAway 𝒢 (X 0) (coord_mem K 0) Nat.one_pos
  let U := (chart K 0).1
  have hRange : u.opensRange = U := Proj.opensRange_awayι 𝒢 (X 0) (coord_mem K 0) Nat.one_pos
  have hu : (⊤ : (Spec (.of (recipRing K))).Opens) ≤ u ⁻¹ᵁ U := by
    simpa only [hRange] using u.preimage_opensRange.ge
  have hv : (⊤ : (Spec (.of K)).Opens) ≤ v ⁻¹ᵁ ⊤ := by simp
  have hup : (⊤ : (Spec (.of K)).Opens) ≤ (v ≫ u) ⁻¹ᵁ U :=
    hv.trans ((TopologicalSpace.Opens.map v.base).map (homOfLE hu)).le
  let : IsClosedImmersion (lineInfinityProjectivePoint K) := infinityPoint_closed K
  let : QuasiCompact (v ≫ u) := (infinityPoint_factor K) ▸ inferInstance
  rw [infinityPoint_factor K, Scheme.Hom.ker_apply]
  have m : chartFraction 𝒢 (coord_mem K 0) 1 ⟨X 1, coord_mem K 1⟩ =
      e.hom.hom (overlapParam K) := rfl
  have hm : Ideal.map e.hom.hom (Ideal.span {overlapParam K}) =
      Ideal.span {e.hom.hom (overlapParam K)} := by simp only [Ideal.map_span, Set.image_singleton]
  rw [m, ← hm]
  apply Ideal.ext
  intro s
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 s
  change e.hom.hom x ∈ RingHom.ker ((v ≫ u).app U).hom ↔
    x ∈ (Ideal.map e.hom.hom (Ideal.span {overlapParam K})).comap e.hom.hom
  have he := ConcreteCategory.bijective_of_isIso e.hom
  rw [Ideal.comap_map_of_bijective _ he, ← recipEval_ker, RingHom.mem_ker, RingHom.mem_ker,
    ← appLE_injective_restriction (v ≫ u) U hup]
  have hComp := Scheme.Hom.appLE_comp_appLE v u U ⊤ ⊤ hu hv
  rw [← hComp, appLE_top_top v hv, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  have hSec := appLE_awayι_awayToSection (𝒜 := 𝒢) Nat.one_pos (coord_mem K 0) hu x
  change (v.appTop).hom ((u.appLE U ⊤ hu).hom ((Proj.awayToSection 𝒢 (X 0)).hom x))
    = 0 ↔ _
  rw [hSec]
  have heval := congrArg (fun f : Γ(Spec (.of (recipRing K)), ⊤) ⟶ CommRingCat.of K =>
      f.hom ((Scheme.ΓSpecIso (.of (recipRing K))).inv.hom x))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (recipEval K)))
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at heval
  have hinv : (Scheme.ΓSpecIso (.of (recipRing K))).hom.hom
      ((Scheme.ΓSpecIso (.of (recipRing K))).inv.hom x) = x :=
    (Scheme.ΓSpecIso (.of (recipRing K))).commRingCatIsoToRingEquiv.apply_symm_apply x
  rw [hinv] at heval
  change (Scheme.ΓSpecIso (.of K)).hom.hom
      (v.appTop.hom ((Scheme.ΓSpecIso (.of (recipRing K))).inv.hom x)) = recipEval K x at heval
  rw [← heval]
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).1).symm

/-- The ideal of the projective infinity section is the zero scheme of `X₁` in `O(1)`. -/
theorem lineInfinityProjectiveIdeal_eq_zeroScheme :
    (lineInfinityProjectivePoint K).ker =
      zeroScheme 𝒫 (twistingSheafModule 𝒢 1) (lineInfinitySection K) := by
  let := twist_invertible K
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (chart K)
    (Stacks.ProjectiveSpace.iSup_basicOpen_X_eq_top K (Fin 2)) ?_
  intro i
  have h := zeroScheme_degreeSection_ideal_basicOpen 𝒢 (coord_mem K i)
    Nat.one_pos 1 ⟨X 1, coord_mem K 1⟩
  change (zeroScheme 𝒫 (twistingSheafModule 𝒢 1) (lineInfinitySection K)).ideal
    (chart K i) = Ideal.span {chartFraction 𝒢 (coord_mem K i) 1 ⟨X 1, coord_mem K 1⟩} at h
  rw [h]
  fin_cases i
  · exact infinityPoint_ideal_reciprocal K
  · change (lineInfinityProjectivePoint K).ker.ideal (chart K 1) =
      Ideal.span {chartFraction 𝒢 (coord_mem K 1) 1 ⟨X 1, coord_mem K 1⟩}
    rw [infinityPoint_ideal_finite, chartFraction_self, Ideal.span_singleton_one]

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.lineInfinityProjectiveIdeal_eq_zeroScheme
#print axioms SemaevGeometry.Abscissa.lineInfinitySection_ne_zero
