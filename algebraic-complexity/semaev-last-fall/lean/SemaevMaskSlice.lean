module

public import SemaevGridReduction
public import SemaevPaperTheorem

/-!
# Coefficients of grid-normal products

Individual monomial powers are reduced separately. Expanding a product
before reduction gives a coefficient formula indexed by the two original
supports, so the terms of a retained output slice can be identified.
-/

@[expose] public section

namespace SemaevLastFall

open MvPolynomial

noncomputable section

theorem coeff_prod_coordinatePolynomials {R σ : Type*} [CommSemiring R] [Fintype σ]
    (p : σ → Polynomial R) (n : ℕ) (small : ∀ i, (p i).natDegree < n)
    (out : σ →₀ ℕ) :
    (∏ i, (p i).eval₂ C (X i)).coeff out = ∏ i, (p i).coeff (out i) := by
  classical
  have expand (i : σ) : (p i).eval₂ C (X i) =
      ∑ j : Fin n, C ((p i).coeff j) * X i ^ (j : ℕ) := by
    rw [Polynomial.eval₂_eq_sum_range' C (small i)]
    exact (Fin.sum_univ_eq_sum_range (fun j => (C ((p i).coeff j) : MvPolynomial σ R) * X i ^ j) n).symm
  have monomialCoeff (a : σ → Fin n) :
      (∏ i, C ((p i).coeff (a i)) * X i ^ (a i : ℕ)).coeff out =
        if ∀ i, out i = (a i : ℕ) then ∏ i, (p i).coeff (a i) else 0 := by
    rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, coeff_prod_X_pow]
    have indicator :
        out = Finsupp.indicator Finset.univ (fun i _ => (a i : ℕ)) ↔
          ∀ i, out i = (a i : ℕ) := by
      simp [Finsupp.ext_iff]
    simp only [indicator, mul_ite, mul_one, mul_zero]
  simp_rw [expand]
  rw [Fintype.prod_sum, coeff_sum]
  simp_rw [monomialCoeff]
  by_cases h : ∀ i, out i < n
  · let a : σ → Fin n := fun i => ⟨out i, h i⟩
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left (fun _ => rfl)]
    · intro b _ different
      apply ite_eq_right
      intro agree
      apply different
      funext i
      exact Fin.ext (agree i).symm
    · simp
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (Polynomial.coeff_eq_zero_of_natDegree_lt ((small i).trans_le hi))]
    apply Finset.sum_eq_zero
    intro a _
    apply ite_eq_right
    intro agree
    exact (not_lt_of_ge hi) ((agree i).symm ▸ (a i).isLt)

variable {F σ : Type*} [Field F] [Fintype σ] [DecidableEq F]

local notation "Row" => MvPolynomial σ F

/-- Each output coefficient is the product of the univariate reduction
coefficients on its coordinates. -/
theorem coeff_reducedMonomial (grid : Finset F) (nonempty : grid.Nonempty)
    (input out : σ →₀ ℕ) :
    (reducedMonomial grid input : Row).coeff out =
      ∏ i, (gridPower grid (input i)).coeff (out i) := by
  unfold reducedMonomial
  apply coeff_prod_coordinatePolynomials _ grid.card _ out
  intro i
  have positive := nonempty.card_pos
  exact ((gridPower_natDegree_le grid nonempty _).trans (min_le_right _ _)).trans_lt (by omega)

/-- Expand the product in the original monomial bases before reducing each
monomial on the shared grid. -/
theorem gridNormal_mul_eq_sum_reducedMonomials (grid : Finset F) (nonempty : grid.Nonempty)
    (q source : Row) :
    gridNormal grid (q * source) =
      ∑ u ∈ q.support, ∑ v ∈ source.support,
        C (q.coeff u * source.coeff v) * reducedMonomial grid (u + v) := by
  classical
  have positive := nonempty.card_pos
  apply eq_of_degreeOf_lt_of_eval_eq grid
  · intro i
    exact (degreeOf_gridInterpolant_le grid _ i).trans_lt (by omega)
  · intro i
    have room : grid.card - 1 < grid.card := by omega
    apply (degreeOf_sum_le _ _ _).trans_lt
    refine lt_of_le_of_lt ?_ room
    refine Finset.sup_le fun u _ => ?_
    apply (degreeOf_sum_le _ _ _).trans
    refine Finset.sup_le fun v _ => ?_
    exact (degreeOf_C_mul_le _ _ _).trans ((degreeOf_reducedMonomial_le grid nonempty _ i).trans
      (min_le_right _ _))
  · intro x hx
    have product : q * source = ∑ u ∈ q.support, ∑ v ∈ source.support,
        monomial (u+v) (q.coeff u * source.coeff v) := by
      calc
        q * source =
            (∑ u ∈ q.support, monomial u (q.coeff u)) *
              (∑ v ∈ source.support, monomial v (source.coeff v)) :=
          congrArg₂ (· * ·) q.as_sum source.as_sum
        _ = _ := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum, monomial_mul_monomial]
    rw [eval_gridNormal grid _ x hx, product]
    simp only [map_sum, map_mul, eval_C, eval_reducedMonomial grid _ x hx, eval_monomial, one_mul]

/-- The exact coefficients of a grid-normal product, before any support
restrictions are imposed on the two factors. -/
theorem coeff_gridNormal_mul (grid : Finset F) (nonempty : grid.Nonempty)
    (q source : Row) (out : σ →₀ ℕ) :
    (gridNormal grid (q * source)).coeff out =
      ∑ u ∈ q.support, ∑ v ∈ source.support, q.coeff u * source.coeff v *
        ∏ i, (gridPower grid (u i + v i)).coeff (out i) := by
  rw [gridNormal_mul_eq_sum_reducedMonomials grid nonempty]
  simp only [coeff_sum, coeff_C_mul, coeff_reducedMonomial grid nonempty, Finsupp.add_apply]

omit [Fintype σ] in
/-- A monomial below the size of the grid needs no univariate reduction. -/
theorem gridPower_eq_X_pow_of_lt (grid : Finset F) {e : ℕ} (small : e < grid.card) :
    gridPower grid e = (Polynomial.X : Polynomial F)^e := by
  symm
  refine Lagrange.eq_interpolate_of_eval_eq (fun y : F => y^e)
    (fun _ _ _ _ h => h) ?_ ?_
  · simpa using small
  · intro y _
    simp

omit [Fintype σ] in
/-- The Lagrange normal form agrees with the monic remainder used in the
dual coefficient test. -/
theorem gridPower_eq_modByMonic (grid : Finset F) (e : ℕ) :
    gridPower grid e =
      (Polynomial.X : Polynomial F)^e %ₘ (∏ y ∈ grid, (Polynomial.X - Polynomial.C y)) := by
  let g : Polynomial F := ∏ y ∈ grid, (Polynomial.X - Polynomial.C y)
  have monic : g.Monic := Polynomial.monic_prod_X_sub_C id _
  have degree : g.degree = (grid.card : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree monic.ne_zero]
    simp [g]
  symm
  refine Lagrange.eq_interpolate_of_eval_eq (fun y : F => y^e)
    (fun _ _ _ _ h => h) ?_ ?_
  · exact degree ▸ Polynomial.degree_modByMonic_lt _ monic
  · intro y hy
    have root : g.eval y = 0 := by
      change (Polynomial.evalRingHom y) g = 0
      unfold g
      rw [map_prod]
      exact Finset.prod_eq_zero hy (by simp)
    have evalRoot : g.eval₂ (RingHom.id F) y = 0 := root
    simpa only [Polynomial.eval₂_id, Polynomial.eval_pow, Polynomial.eval_X, id_eq] using
      (Polynomial.eval₂_modByMonic_eq_self_of_root (p := (Polynomial.X : Polynomial F)^e) evalRoot)

/-- The multiplier exponents on the selected boundary slice. -/
def onMultiplierSlice [DecidableEq σ] (selected tested : Finset σ) (C : ℕ)
    (u : σ →₀ ℕ) : Prop :=
  tested ⊆ largeAxes (C+1) u ∧
    (∀ i ∈ selected, i ∉ tested → u i = C) ∧
    (∀ i ∉ tested, u i ≤ C)

/-- The source is read at its top power on every frozen core axis. -/
def onFrozenSourceFace (selected tested : Finset σ) (d : ℕ) (v : σ →₀ ℕ) : Prop :=
  ∀ i ∈ selected, i ∉ tested → v i = d

open scoped Classical in
/-- The selected tested coordinates use the univariate grid remainder.
The exterior coordinates use ordinary coefficient convolution. -/
def retainedSliceCoefficient (grid : Finset F) (q source : Row)
    (selected tested : Finset σ) (C d : ℕ) (out : σ →₀ ℕ) : F :=
  ∑ u ∈ q.support.filter (onMultiplierSlice selected tested C),
    ∑ v ∈ source.support.filter (onFrozenSourceFace selected tested d),
      if ∀ i ∉ selected, out i = u i+v i then
        q.coeff u * source.coeff v *
          ∏ i ∈ tested, (gridPower grid (u i+v i)).coeff (out i)
      else 0

open scoped Classical in
/-- A retained coefficient depends exactly on the boundary multiplier slice
and the leading source face. Grid reduction is used only on the tested axes.
The untested exterior axes retain ordinary polynomial multiplication. -/
theorem coeff_gridNormal_mul_retainedSlice
    (grid : Finset F) (nonempty : grid.Nonempty) (q source : Row)
    (selected tested : Finset σ) (included : tested ⊆ selected)
    (C d : ℕ) (unwrapped : C+d < grid.card)
    (sourceBound : ∀ i, source.degreeOf i ≤ d)
    (maximal : ∀ u ∈ q.support, selected ⊆ largeAxes C u →
      (largeAxes (C+1) u).card ≤ tested.card)
    (out : σ →₀ ℕ)
    (outTested : ∀ i ∈ tested, C+1+d ≤ out i)
    (outFrozen : ∀ i ∈ selected, i ∉ tested → out i = C+d) :
    (gridNormal grid (q * source)).coeff out =
      retainedSliceCoefficient grid q source selected tested C d out := by
  classical
  let factors (u v : σ →₀ ℕ) (i : σ) :=
    (gridPower grid (u i+v i)).coeff (out i)
  have sourceExp (v : σ →₀ ℕ) (hv : v ∈ source.support) (i : σ) :
      v i ≤ d := (le_degreeOf_of_mem_support i hv).trans (sourceBound i)
  have shape (u v : σ →₀ ℕ) (hu : u ∈ q.support) (hv : v ∈ source.support)
      (contributes : ∏ i, factors u v i ≠ 0) :
      onMultiplierSlice selected tested C u ∧ onFrozenSourceFace selected tested d v := by
    have reduction (i : σ) : out i ≤ u i+v i := by
      apply le_of_not_gt
      intro exceeds
      apply contributes
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (((gridPower_natDegree_le grid nonempty _).trans (min_le_left _ _)).trans_lt exceeds)
    have outSelected (i : σ) (hi : i ∈ selected) : C+d ≤ out i := by
      by_cases tested' : i ∈ tested
      · exact (Nat.le_succ _).trans (by simpa [Nat.add_right_comm] using outTested i tested')
      · rw [outFrozen i hi tested']
    obtain ⟨testHigh, frozen, exterior⟩ :=
      coefficientSliceSupport selected tested (u : σ → ℕ) (v : σ → ℕ) (out : σ → ℕ)
        (sourceExp v hv) reduction outSelected outTested (maximal u hu) unwrapped
    exact ⟨⟨testHigh, fun i hi hn => (frozen i hi hn).1, fun i hi => (exterior i hi).1⟩,
      fun i hi hn => (frozen i hi hn).2⟩
  have splitFactors (u v : σ →₀ ℕ) (hv : v ∈ source.support)
      (keepU : onMultiplierSlice selected tested C u)
      (keepV : onFrozenSourceFace selected tested d v) :
      ∏ i, factors u v i =
        if ∀ i ∉ selected, out i = u i+v i then ∏ i ∈ tested, factors u v i else 0 := by
    have outside (i : σ) (hi : i ∉ tested) :
        factors u v i = if out i = u i+v i then 1 else 0 := by
      unfold factors
      rw [gridPower_eq_X_pow_of_lt grid
        ((Nat.add_le_add (keepU.2.2 i hi) (sourceExp v hv i)).trans_lt unwrapped),
        Polynomial.coeff_X_pow]
    by_cases agree : ∀ i ∉ selected, out i = u i+v i
    · rw [ite_eq_left agree]
      symm
      apply Finset.prod_subset (Finset.subset_univ tested)
      intro i _ hi
      rw [outside i hi]
      apply ite_eq_left
      by_cases selected' : i ∈ selected
      · rw [outFrozen i selected' hi, keepU.2.1 i selected' hi, keepV i selected' hi]
      · exact agree i selected'
    · rw [ite_eq_right agree]
      push Not at agree
      obtain ⟨i, hi, different⟩ := agree
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [outside i (fun member => hi (included member)), ite_eq_right different])
  rw [coeff_gridNormal_mul grid nonempty, retainedSliceCoefficient]
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases keepU : onMultiplierSlice selected tested C u
  · rw [ite_eq_left keepU]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases keepV : onFrozenSourceFace selected tested d v
    · rw [ite_eq_left keepV]
      change q.coeff u * source.coeff v * (∏ i, factors u v i) = _
      rw [splitFactors u v hv keepU keepV]
      split <;> simp [factors, *]
    · rw [ite_eq_right keepV]
      have zero : ∏ i, factors u v i = 0 :=
        not_not.mp (fun contributes => keepV (shape u v hu hv contributes).2)
      change q.coeff u * source.coeff v * (∏ i, factors u v i) = _
      rw [zero, mul_zero]
  · rw [ite_eq_right keepU]
    apply Finset.sum_eq_zero
    intro v hv
    have zero : ∏ i, factors u v i = 0 :=
      not_not.mp (fun contributes => keepU (shape u v hu hv contributes).1)
    change q.coeff u * source.coeff v * (∏ i, factors u v i) = _
    rw [zero, mul_zero]

open scoped Classical in
/-- If a masked multiplier fails the stricter mask and its product is below
the cap, then a nonempty input slice has every retained coefficient zero. -/
theorem exists_nonempty_zero_retainedSlice_of_not_isMasked
    (grid : Finset F) (nonempty : grid.Nonempty) (q source : Row)
    (C d K : ℕ) (unwrapped : C+d < grid.card)
    (sourceBound : ∀ i, source.degreeOf i ≤ d)
    (masked : IsMasked (C+1) K q) (notStrict : ¬ IsMasked C K q)
    (small : (gridNormal grid (q * source)).totalDegree < (K+1)*(C+d)) :
    ∃ selected tested : Finset σ, tested ⊆ selected ∧ selected.card = K+1 ∧
      tested.card ≤ K ∧ (q.support.filter (onMultiplierSlice selected tested C)).Nonempty ∧
      ∀ out : σ →₀ ℕ,
        (∀ i ∈ tested, C+1+d ≤ out i) →
        (∀ i ∈ selected, i ∉ tested → out i = C+d) →
        retainedSliceCoefficient grid q source selected tested C d out = 0 := by
  classical
  let bad := q.support.filter (fun u : σ →₀ ℕ => K < (largeAxes C u).card)
  have badExists : bad.Nonempty := by
    by_contra noBad
    apply notStrict
    intro u hu
    exact le_of_not_gt (fun large => noBad ⟨u, Finset.mem_filter.mpr ⟨hu, large⟩⟩)
  obtain ⟨u, hu, best⟩ :=
    Finset.exists_max_image bad (fun v : σ →₀ ℕ => (largeAxes (C+1) v).card) badExists
  let tested := largeAxes (C+1) u
  have huSupp := (Finset.mem_filter.mp hu).1
  have high : tested ⊆ largeAxes C u := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
  have testSize : tested.card ≤ K := masked u huSupp
  have enough : K+1 ≤ (largeAxes C u).card := (Finset.mem_filter.mp hu).2
  obtain ⟨selected, included, near, size⟩ :=
    Finset.exists_subsuperset_card_eq high (testSize.trans (Nat.le_succ _)) enough
  have exterior (i : σ) (outside : i ∉ tested) : u i ≤ C := by
    apply le_of_not_gt
    intro tooHigh
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _, tooHigh⟩)
  have uSlice : onMultiplierSlice selected tested C u := by
    refine ⟨Finset.Subset.rfl, ?_, exterior⟩
    intro i hi outside
    exact le_antisymm (exterior i outside) (Finset.mem_filter.mp (near hi)).2
  have maximal (v : σ →₀ ℕ) (hv : v ∈ q.support) (vNear : selected ⊆ largeAxes C v) :
      (largeAxes (C+1) v).card ≤ tested.card := by
    have vBad : K < (largeAxes C v).card := by
      simpa [size] using Finset.card_le_card vNear
    exact best v (Finset.mem_filter.mpr ⟨hv, vBad⟩)
  refine ⟨selected, tested, included, size, testSize,
    ⟨u, Finset.mem_filter.mpr ⟨huSupp, uSlice⟩⟩, ?_⟩
  intro out outTested outFrozen
  rw [← coeff_gridNormal_mul_retainedSlice grid nonempty q source selected tested included
    C d unwrapped sourceBound maximal out outTested outFrozen]
  by_contra contributes
  have outputDegree := MvPolynomial.le_totalDegree (mem_support_iff.mpr contributes)
  rw [Finsupp.sum_fintype out (fun _ e => e) (fun _ => rfl)] at outputDegree
  have coreDegree : ∑ i ∈ selected, out i ≤ ∑ i : σ, out i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have cap := retainedSliceOverCap selected (out : σ → ℕ) size small (fun i hi => by
    by_cases active : i ∈ tested
    · have testedOutput := outTested i active
      omega
    · rw [outFrozen i hi active])
  exact (not_lt_of_ge (coreDegree.trans outputDegree)) cap

open scoped Classical in
/-- With no tested axes the retained product is an ordinary polynomial
product of the nonzero multiplier slice and the nonzero leading face. -/
theorem retainedSlice_exists_nonzero_of_no_tested
    (grid : Finset F) (q source : Row) (selected : Finset σ) (C d : ℕ)
    (qSlice : (q.support.filter (onMultiplierSlice selected ∅ C)).Nonempty)
    (sourceFace : (source.support.filter (onFrozenSourceFace selected ∅ d)).Nonempty) :
    ∃ out : σ →₀ ℕ, (∀ i ∈ selected, out i = C+d) ∧
      retainedSliceCoefficient grid q source selected ∅ C d out ≠ 0 := by
  classical
  let A := q.support.filter (onMultiplierSlice selected ∅ C)
  let B := source.support.filter (onFrozenSourceFace selected ∅ d)
  let restrict (p : Row) (allowed : Finset (σ →₀ ℕ)) : Row :=
    ∑ u ∈ allowed, monomial u (p.coeff u)
  have restrictedNonzero (p : Row) (allowed : Finset (σ →₀ ℕ))
      (subset : allowed ⊆ p.support) (existsTerm : allowed.Nonempty) : restrict p allowed ≠ 0 := by
    obtain ⟨u, hu⟩ := existsTerm
    have hcoeff : (restrict p allowed).coeff u = p.coeff u := by
      unfold restrict
      rw [coeff_sum, Finset.sum_eq_single u]
      · simp
      · intro v _ different
        simp [different]
      · exact fun absent => (absent hu).elim
    intro zero
    apply mem_support_iff.mp (subset hu)
    simpa [zero] using hcoeff.symm
  have prodNe : restrict q A * restrict source B ≠ 0 := mul_ne_zero
    (restrictedNonzero q A (Finset.filter_subset _ _) qSlice)
    (restrictedNonzero source B (Finset.filter_subset _ _) sourceFace)
  obtain ⟨out, nonzero⟩ : ∃ out, (restrict q A * restrict source B).coeff out ≠ 0 := by
    by_contra! allZero
    apply prodNe
    ext out
    simpa using allZero out
  have expand : (restrict q A * restrict source B).coeff out =
      ∑ u ∈ A, ∑ v ∈ B, if u+v = out then q.coeff u * source.coeff v else 0 := by
    unfold restrict
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial]
  have frozenOf (u v : σ →₀ ℕ) (hu : u ∈ A) (hv : v ∈ B) (i : σ) (hi : i ∈ selected) :
      u i+v i = C+d := by
    have qAt := (Finset.mem_filter.mp hu).2.2.1 i hi (Finset.notMem_empty _)
    have sAt := (Finset.mem_filter.mp hv).2 i hi (Finset.notMem_empty _)
    rw [qAt, sAt]
  obtain ⟨u, hu, v, hv, hterm⟩ :
      ∃ u ∈ A, ∃ v ∈ B, (if u+v = out then q.coeff u * source.coeff v else 0) ≠ 0 := by
    rw [expand] at nonzero
    obtain ⟨u, hu, sum⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
    obtain ⟨v, hv, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero sum
    exact ⟨u, hu, v, hv, term⟩
  have outEq : u+v = out := by
    by_contra difference
    exact hterm (ite_eq_right difference)
  have frozen (i : σ) (hi : i ∈ selected) : out i = C+d := by
    rw [← outEq, Finsupp.add_apply]
    exact frozenOf u v hu hv i hi
  refine ⟨out, frozen, ?_⟩
  suffices same : (restrict q A * restrict source B).coeff out =
      retainedSliceCoefficient grid q source selected ∅ C d out from same ▸ nonzero
  rw [expand, retainedSliceCoefficient]
  change (∑ u ∈ A, ∑ v ∈ B, if u+v = out then q.coeff u * source.coeff v else 0) =
    ∑ u ∈ A, ∑ v ∈ B, if ∀ i ∉ selected, out i = u i+v i then
      q.coeff u * source.coeff v * (∏ i ∈ (∅ : Finset σ), (gridPower grid (u i+v i)).coeff (out i))
      else 0
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have agrees : (a+b = out) ↔ ∀ i ∉ selected, out i = a i+b i := by
    constructor
    · intro h i _
      exact (congrArg (fun v : σ →₀ ℕ => v i) h).symm
    · intro h
      ext i
      change a i+b i = out i
      by_cases here : i ∈ selected
      · rw [frozenOf a b ha hb i here, frozen i here]
      · exact (h i here).symm
  simp only [agrees, Finset.prod_empty, mul_one]

open scoped Classical in
/-- The algebraic mask step reduces to injectivity on the positive-axis
retained slices. The slice with no tested axes is handled by the domain
property and the full source monomial. -/
theorem isMasked_of_positive_retainedSlice_injective
    (grid : Finset F) (nonempty : grid.Nonempty) (q source : Row)
    (C d K : ℕ) (unwrapped : C+d < grid.card)
    (sourceBound : ∀ i, source.degreeOf i ≤ d)
    (sourceTop : ∃ v ∈ source.support, ∀ i, v i = d)
    (masked : IsMasked (C+1) K q)
    (small : (gridNormal grid (q * source)).totalDegree < (K+1)*(C+d))
    (positiveTest : ∀ selected tested : Finset σ, tested ⊆ selected →
      selected.card = K+1 → tested.card ≤ K → tested.Nonempty →
      (q.support.filter (onMultiplierSlice selected tested C)).Nonempty →
      ∃ out : σ →₀ ℕ, (∀ i ∈ tested, C+1+d ≤ out i) ∧
        (∀ i ∈ selected, i ∉ tested → out i = C+d) ∧
        retainedSliceCoefficient grid q source selected tested C d out ≠ 0) :
    IsMasked C K q := by
  classical
  by_contra fails
  obtain ⟨selected, tested, included, size, testSize, qSlice, zero⟩ :=
    exists_nonempty_zero_retainedSlice_of_not_isMasked grid nonempty q source
      C d K unwrapped sourceBound masked fails small
  by_cases active : tested.Nonempty
  · obtain ⟨out, testedOutput, frozenOutput, nonzero⟩ :=
      positiveTest selected tested included size testSize active qSlice
    exact nonzero (zero out testedOutput frozenOutput)
  · have noTest : tested = ∅ := Finset.not_nonempty_iff_eq_empty.mp active
    subst tested
    obtain ⟨v, vMem, top⟩ := sourceTop
    have sourceFace : (source.support.filter (onFrozenSourceFace selected ∅ d)).Nonempty :=
      ⟨v, Finset.mem_filter.mpr ⟨vMem, fun i _ _ => top i⟩⟩
    obtain ⟨out, frozenOutput, nonzero⟩ :=
      retainedSlice_exists_nonzero_of_no_tested grid q source selected C d qSlice sourceFace
    exact nonzero (zero out (by simp) (fun i hi _ => frozenOutput i hi))

end

section Paper

variable {F : Type*} [Field F] [DecidableEq F]

open scoped Classical in
/-- The positive-axis coefficient test on the exact slices that arise
from a normal multiplier at the paper's mask threshold. -/
def PaperPositiveSliceTest (W : WeierstrassCurve.Affine F) (n : ℕ) : Prop :=
  ∀ (draw : OrderedSample F (paperGridSize (n+1))) (q : MvPolynomial (Fin (n+1)) F),
    (∀ i, q.degreeOf i < (sampleGrid draw).card) →
    ∀ selected tested : Finset (Fin (n+1)), tested ⊆ selected →
      selected.card = paperMaskCount (n+1)+1 →
      tested.card ≤ paperMaskCount (n+1) → tested.Nonempty →
      (q.support.filter (onMultiplierSlice selected tested (paperMaskCutoff (n+1)))).Nonempty →
      ∃ out : Fin (n+1) →₀ ℕ,
        (∀ i ∈ tested, paperMaskCutoff (n+1)+1+paperSourceDegree (n+1) ≤ out i) ∧
        (∀ i ∈ selected, i ∉ tested → out i = paperMaskCutoff (n+1)+paperSourceDegree (n+1)) ∧
        retainedSliceCoefficient (sampleGrid draw) q (recursiveSemaevAt n W draw.1)
          selected tested (paperMaskCutoff (n+1)) (paperSourceDegree (n+1)) out ≠ 0

/-- Positive-axis slice injectivity implies the exact mask hypothesis
used by the paper's finite-sample lower-bound theorem. -/
theorem paperCoefficientTest_of_positiveSliceTest (W : WeierstrassCurve.Affine F)
    (n : ℕ) (large : 4 ≤ n+1) (test : PaperPositiveSliceTest W n) :
    PaperCoefficientTest W n := by
  classical
  intro draw q normal masked low
  let r := n+1
  let N := paperGridSize r
  let d := paperSourceDegree r
  let C := paperMaskCutoff r
  let K := paperMaskCount r
  let grid := sampleGrid draw
  let source := recursiveSemaevAt n W draw.1
  have gridCard : grid.card = N := sampleGrid_card draw
  have gridSize : N = r*d := rfl
  have size : 4*d ≤ N := by
    rw [gridSize]
    exact Nat.mul_le_mul_right _ large
  have dPos : 0 < d := by unfold d paperSourceDegree; positivity
  have NPos : 0 < N := by omega
  have gridNonempty : grid.Nonempty := Finset.card_pos.mp (gridCard ▸ NPos)
  have cutoff : C+d = N/2-d := by
    change N/2-2*d+d = N/2-d
    omega
  have unwrapped : C+d < grid.card := by omega
  have cap : paperLowerCap r = (K+1)*(C+d) := by
    unfold paperLowerCap
    rw [← cutoff]
  have capPositive : 0 < paperLowerCap r := by
    rw [cap]
    positivity
  have short : (gridNormal grid (q*source)).totalDegree < (K+1)*(C+d) := by
    rw [← cap, mul_comm q source]
    exact low.trans_lt (Nat.sub_lt capPositive (by decide))
  have head : ∃ v ∈ source.support, ∀ i, v i = d := by
    let v := semaevUniformExponent (Fin r) d
    refine ⟨v, mem_support_iff.mpr ?_, fun i => semaevUniformExponent_apply d i⟩
    change (recursiveSemaevAt n W draw.1).coeff (semaevUniformExponent (Fin (n+1)) (2^n)) ≠ 0
    rw [recursiveSemaevAt_topCoefficient]
    exact one_ne_zero
  exact isMasked_of_positive_retainedSlice_injective grid gridNonempty q source C d K unwrapped
    (recursiveSemaevAt_degreeOf_le n W draw.1) head masked short (test draw q normal)

end Paper

end SemaevLastFall
