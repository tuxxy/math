module

public import SemaevAbscissa
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two affine charts of the Weierstrass scheme are integral and meet
on a nonempty open subset. -/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace

universe u

variable {K : Type u} [Field K]

theorem isDomain_finiteChart (a b : K) : IsDomain (AbscissaChart (finiteEquation a b)) := by
  let W : WeierstrassCurve.Affine K := ⟨0, 0, 0, a, b⟩
  have h : W.polynomial = X^2 - C (finiteEquation a b) :=
    shortWeierstrassPolynomial W rfl rfl rfl
  unfold AbscissaChart
  rw [← h]
  exact inferInstanceAs (IsDomain W.CoordinateRing)

private theorem infinityEquation_trailingDegree (a b : K) :
    (infinityEquation a b).natTrailingDegree = 1 := by
  let q : K[X] := 1 + C a * X^2 + C b * X^3
  have hc : q.coeff 0 = 1 := by simp [q]
  have hne : q ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hc
    exact zero_ne_one hc
  have hzero : q.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (hc ▸ one_ne_zero))
  have h : infinityEquation a b = X * q := by
    calc
      _ = (infinityEquation a b).eval₂ C X := eval₂_C_X.symm
      _ = _ := by rw [infinityEquation_eval₂]; unfold q; ring
  rw [h, natTrailingDegree_mul X_ne_zero hne, natTrailingDegree_X, hzero, add_zero]

theorem isDomain_infinityChart (a b : K) : IsDomain (AbscissaChart (infinityEquation a b)) := by
  let p : K[X][X] := X^2 - C (infinityEquation a b)
  have hm : p.Monic := monic_X_pow_sub_C _ (by decide)
  have hd : p.natDegree = 2 := by
    change (X^2 - C (infinityEquation a b)).natDegree = 2
    rw [natDegree_X_pow_sub_C]
  change IsDomain (AdjoinRoot p)
  apply AdjoinRoot.isDomain_of_prime
  refine Irreducible.prime ?_
  by_contra hi
  obtain ⟨f, g, hfg, hadd⟩ := (hm.not_irreducible_iff_exists_add_mul_eq_coeff hd).mp hi
  have h₀ : -infinityEquation a b = f*g := by
    simpa [p, coeff_sub, coeff_C, coeff_X_pow] using hfg
  have h₁ : 0 = f+g := by simpa [p, coeff_sub, coeff_C, coeff_X_pow] using hadd
  have hg : g = -f := by
    linear_combination -h₁
  have hsq : f^2 = infinityEquation a b := by
    rw [hg] at h₀
    linear_combination h₀
  have hf : f ≠ 0 := by
    intro h
    have hn := infinityEquation_trailingDegree a b
    rw [h, zero_pow (by decide)] at hsq
    rw [← hsq, natTrailingDegree_zero] at hn
    omega
  have h := congrArg natTrailingDegree hsq
  rw [infinityEquation_trailingDegree, pow_two, natTrailingDegree_mul hf hf] at h
  omega

private theorem axis_ne_zero (rhs : K[X]) : axis rhs ≠ 0 := by
  have hi : Function.Injective (AdjoinRoot.of (X^2-C rhs)) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow_sub_C _ (by decide))
      (by rw [degree_X_pow_sub_C (by decide : 0 < 2)]; decide)
  rw [axis_eq_algebraMap, AdjoinRoot.algebraMap_eq, ← map_zero (AdjoinRoot.of (X^2-C rhs))]
  exact hi.ne X_ne_zero

private theorem quarticFactor_ne_zero (a b : K) : quarticFactor a b ≠ 0 := by
  intro h
  simpa using congrArg (originEval a b) h

theorem quarticOriginOpen_isDomain (a b : K) : IsDomain (QuarticOriginOpen a b) := by
  let := isDomain_infinityChart a b
  exact Localization.Away.isDomain (quarticFactor_ne_zero a b)

/-- The local equation of the origin is a non-zero-divisor. -/
theorem quarticOriginOpen_ordinate_isRegular (a b : K) :
    IsRegular (algebraMap _ (QuarticOriginOpen a b) (ordinate (infinityEquation a b))) := by
  let := isDomain_infinityChart a b
  let := quarticOriginOpen_isDomain a b
  let j : AbscissaChart (infinityEquation a b) →+* QuarticOriginOpen a b := algebraMap _ _
  have inj : Function.Injective j := IsLocalization.injective (QuarticOriginOpen a b)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (quarticFactor_ne_zero a b))
  have hx : j (axis (infinityEquation a b)) ≠ 0 := by
    rw [← j.map_zero]
    exact inj.ne (axis_ne_zero _)
  apply isRegular_iff_ne_zero.mpr
  intro hy
  have e : Ideal.span {j (axis (infinityEquation a b))} =
      Ideal.span {j (ordinate (infinityEquation a b))} ^ 2 := quarticOpen_axisIdeal_eq_square a b
  have hbot : (⊥ : Ideal (QuarticOriginOpen a b)) ^ 2 = ⊥ := by simp [pow_two]
  change j (ordinate (infinityEquation a b)) = 0 at hy
  rw [hy, Ideal.span_singleton_zero, hbot, Ideal.span_singleton_eq_bot] at e
  exact hx e

/-- The finite and reciprocal affine charts of the glued curve. -/
noncomputable def curveCover (a b : K) : (gluedCurve a b).OpenCover where
  I₀ := Bool
  X
    | false => Spec (CommRingCat.of (AbscissaChart (finiteEquation a b)))
    | true => Spec (CommRingCat.of (AbscissaChart (infinityEquation a b)))
  f
    | false => pushout.inl (curveOverlapFinite a b) (curveOverlapInfinity a b)
    | true => pushout.inr (curveOverlapFinite a b) (curveOverlapInfinity a b)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => ?_⟩
    · rcases pushout_charts_cover (curveOverlapFinite a b) (curveOverlapInfinity a b) x with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    · cases i <;> infer_instance

/-- The glued Weierstrass scheme is integral over every ground field. -/
theorem gluedCurve_isIntegral (a b : K) : IsIntegral (gluedCurve a b) := by
  let := isDomain_finiteChart a b
  let := isDomain_infinityChart a b
  let f := curveOverlapFinite a b
  let g := curveOverlapInfinity a b
  let l := pushout.inl f g
  let r := pushout.inr f g
  have reduced (i : (curveCover a b).I₀) : IsReduced ((curveCover a b).X i) := by
    change Bool at i
    cases i
    · change IsReduced (Spec (CommRingCat.of (AbscissaChart (finiteEquation a b))))
      infer_instance
    · change IsReduced (Spec (CommRingCat.of (AbscissaChart (infinityEquation a b))))
      infer_instance
  let := reduced
  have hnonempty : (Set.range f).Nonempty := by
    let P : PrimeSpectrum (AbscissaChart (finiteEquation a b)) := ⟨⊥, Ideal.isPrime_bot⟩
    refine ⟨P, ?_⟩
    change P ∈ Set.range (curveOverlapFinite a b)
    rw [curveOverlapFinite_eq_specMap]
    change P ∈ Set.range (PrimeSpectrum.comap (algebraMap _ (ReciprocalOpen (finiteEquation a b))))
    rw [PrimeSpectrum.localization_away_comap_range (ReciprocalOpen (finiteEquation a b))
      (axis (finiteEquation a b))]
    exact fun e => axis_ne_zero _ ((Ideal.mem_bot).mp e)
  have hnonempty' : (Set.range g).Nonempty := by
    obtain ⟨_, ⟨p, rfl⟩⟩ := hnonempty
    exact ⟨g p, Set.mem_range_self p⟩
  have hdense : Dense (Set.range g) :=
    (preirreducibleSpace_iff_open_dense _).mp inferInstance g.isOpenEmbedding.isOpen_range hnonempty'
  have hcover (z : gluedCurve a b) : z ∈ closure (Set.range l) := by
    rcases pushout_charts_cover f g z with hz | ⟨t, rfl⟩
    · exact subset_closure hz
    · apply closure_mono (s := r '' Set.range g)
      · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
        exact ⟨f s, pushout_condition_apply f g s⟩
      · exact image_closure_subset_closure_image r.continuous
          ⟨t, (hdense.closure_eq.symm ▸ Set.mem_univ t), rfl⟩
  have hclose : closure (Set.range l) = Set.univ := Set.eq_univ_of_forall hcover
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨(irreducibleSpace_def _).mpr ?_, IsReduced.of_openCover (gluedCurve a b) (curveCover a b)⟩
  change IsIrreducible (Set.univ : Set ↥(gluedCurve a b))
  rw [← hclose]
  apply IsIrreducible.closure
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image l l.continuous.continuousOn

theorem gluedCurveStructure_flat (a b : K) : Flat (gluedCurveStructure a b) :=
  inferInstance

theorem gluedCurveStructure_universallyOpen (a b : K) : UniversallyOpen (gluedCurveStructure a b) :=
  inferInstance

theorem originRationalPoint_isClosedImmersion (a b : K) [IsSeparated (gluedCurveStructure a b)] :
    IsClosedImmersion (originRationalPoint a b) := by
  have : IsClosedImmersion (originRationalPoint a b ≫ gluedCurveStructure a b) := by
    rw [originRationalPoint_over]
    infer_instance
  exact IsClosedImmersion.of_comp _ (gluedCurveStructure a b)

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.gluedCurve_isIntegral
#print axioms SemaevGeometry.Abscissa.quarticOriginOpen_ordinate_isRegular
