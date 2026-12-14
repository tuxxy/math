module

public import SemaevRectangularSlice
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The projective evaluation of the multihomogenized Semaev section

The section has one numerator and denominator variable per input. On
normalised projective pairs its evaluation is the recursive Semaev law,
including tuples with more than one infinite input.
-/

@[expose] public section

namespace SemaevLastFall

open MvPolynomial
open scoped Classical

noncomputable section

section HomogeneousEvaluation

variable {A σ τ : Type*} [CommSemiring A] [Fintype σ]

/-- Multihomogenize to individual degree `d`, with numerator variables in
the left summand and denominator variables in the right summand. -/
def multihomogenize (d : ℕ) (p : MvPolynomial σ A) : MvPolynomial (σ ⊕ σ) A :=
  ∑ e ∈ p.support, C (p.coeff e) *
    ∏ i, X (Sum.inl i) ^ e i * X (Sum.inr i) ^ (d-e i)

/-- The value of one homogenized monomial on the input pairs. -/
def homogeneousWeight (d : ℕ) (z : σ → A × A) (e : σ →₀ ℕ) : A :=
  ∏ i, (z i).1 ^ e i * (z i).2 ^ (d-e i)

/-- Evaluation of a multihomogenization at projective coordinate pairs. -/
def homogeneousEval (d : ℕ) (z : σ → A × A) : MvPolynomial σ A →ₗ[A] A :=
  (Finsupp.linearCombination A (homogeneousWeight d z)).comp
    (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap

theorem homogeneousEval_monomial (d : ℕ) (z : σ → A×A) (e : σ →₀ ℕ) (c : A) :
    homogeneousEval d z (monomial e c) = c * homogeneousWeight d z e := by
  change Finsupp.linearCombination A (homogeneousWeight d z) (Finsupp.single e c) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

theorem homogeneousEval_sum (d : ℕ) (z : σ → A×A) (p : MvPolynomial σ A) :
    homogeneousEval d z p = ∑ e ∈ p.support, p.coeff e * homogeneousWeight d z e := by
  nth_rw 1 [p.as_sum]
  simp only [map_sum, homogeneousEval_monomial]

theorem eval_multihomogenize (d : ℕ) (z : σ → A×A) (p : MvPolynomial σ A) :
    eval (Sum.elim (fun i => (z i).1) (fun i => (z i).2)) (multihomogenize d p) =
      homogeneousEval d z p := by
  rw [homogeneousEval_sum]
  simp only [multihomogenize, homogeneousWeight, map_sum, map_mul, eval_C, map_prod, map_pow,
    eval_X, Sum.elim_inl, Sum.elim_inr]

/-- On the standard affine chart homogenization has no effect on values. -/
theorem homogeneousEval_affine (d : ℕ) (x : σ → A) (p : MvPolynomial σ A) :
    homogeneousEval d (fun i => (x i,1)) p = eval x p := by
  calc
    _ = ∑ e ∈ p.support, p.coeff e * homogeneousWeight d (fun i => (x i,1)) e :=
      homogeneousEval_sum _ _ _
    _ = ∑ e ∈ p.support, eval x (monomial e (p.coeff e)) := by
      simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        homogeneousWeight, one_pow, mul_one]
    _ = _ := by rw [← map_sum, ← p.as_sum]

/-- Reindexing the source simply reindexes its projective coordinate pairs. -/
theorem homogeneousEval_rename [Fintype τ] (d : ℕ) (z : τ → A×A) (e : σ ≃ τ)
    (p : MvPolynomial σ A) :
    homogeneousEval d z (rename e p) = homogeneousEval d (z ∘ e) p := by
  nth_rw 1 [p.as_sum]
  simp only [map_sum, rename_monomial, homogeneousEval_monomial]
  rw [homogeneousEval_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply congrArg (fun a => p.coeff v * a)
  unfold homogeneousWeight
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply, Function.comp_apply]

/-- On the retained axes, the sum of chart monomials is the homogenized frozen face. -/
theorem homogeneousEval_frozenLeadingFace_reindex {F : Type*} [Field F] (p : MvPolynomial σ F)
    (selected tested : Finset σ) (d n : ℕ)
    (axes : Fin n ≃ SliceExterior (selected \ tested)) (z : Fin n → F × F) :
    homogeneousEval d z (rename axes.symm (frozenLeadingFace p (selected \ tested) d)) =
      ∑ v ∈ p.support.filter (onFrozenSourceFace selected tested d),
        p.coeff v * ∏ i, (z i).1 ^ v (axes i).val * (z i).2 ^ (d-v (axes i).val) := by
  have filters : p.support.filter (onFrozenSourceFace (selected \ tested) ∅ d) =
      p.support.filter (onFrozenSourceFace selected tested d) := by
    ext v
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => (onFrozenSourceFace_eq_sdiff selected tested d v).symm
  rw [homogeneousEval_rename, frozenLeadingFace, map_sum, filters]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [sliceExteriorTerm, homogeneousEval_monomial, homogeneousWeight,
    sliceExteriorExponent_apply, Function.comp_apply]
  congr 1
  rw [← axes.prod_comp]
  simp only [Equiv.symm_apply_apply]

private theorem homogeneousEval_rename_withFintype (targetAxes : Fintype τ)
    (d : ℕ) (z : τ → A×A) (e : σ ≃ τ) (p : MvPolynomial σ A) :
    @homogeneousEval A τ _ targetAxes d z (rename e p) = homogeneousEval d (z ∘ e) p := by
  let : Fintype τ := targetAxes
  exact homogeneousEval_rename d z e p

/-- Independently scaling each homogeneous coordinate pair scales the
section by the product of the scalars to its prescribed degree. -/
theorem homogeneousEval_scale (d : ℕ) (z : σ → A×A) (s : σ → A)
    (p : MvPolynomial σ A) (bounded : ∀ i, p.degreeOf i ≤ d) :
    homogeneousEval d (fun i => (s i * (z i).1, s i * (z i).2)) p =
      (∏ i, (s i)^d) * homogeneousEval d z p := by
  simp only [homogeneousEval_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e supported => ?_
  have factor (i : σ) :
      (s i * (z i).1)^e i * (s i * (z i).2)^(d-e i) =
        (s i)^d * ((z i).1^e i * (z i).2^(d-e i)) := by
    have fits := (le_degreeOf_of_mem_support i supported).trans (bounded i)
    simp only [mul_pow]
    calc
      _ = ((s i)^e i * (s i)^(d-e i)) * ((z i).1^e i * (z i).2^(d-e i)) := by ac_rfl
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le fits]
  simp only [homogeneousWeight, factor, Finset.prod_mul_distrib]
  ac_rfl

/-- Coordinates for one of the two standard affine charts of a
projective line. `true` selects the reciprocal chart. -/
def semaevChartPair (reciprocal : Bool) (x : A) : A×A :=
  if reciprocal then (1,x) else (x,1)

/-- The local equation of a multihomogeneous polynomial on a product of
the selected affine charts. -/
def multihomogenizeChart (d : ℕ) (p : MvPolynomial σ A) (reciprocal : σ → Bool) :
    MvPolynomial σ A :=
  eval₂ C (Sum.elim (fun i => (semaevChartPair (reciprocal i) (X i : MvPolynomial σ A)).1)
    (fun i => (semaevChartPair (reciprocal i) (X i : MvPolynomial σ A)).2))
    (multihomogenize d p)

/-- Evaluating the local chart equation is exactly evaluation on that
chart's homogeneous representatives. -/
theorem eval_multihomogenizeChart (d : ℕ) (p : MvPolynomial σ A) (reciprocal : σ → Bool)
    (x : σ → A) :
    eval x (multihomogenizeChart d p reciprocal) =
      eval (Sum.elim (fun i => (semaevChartPair (reciprocal i) (x i)).1)
        (fun i => (semaevChartPair (reciprocal i) (x i)).2)) (multihomogenize d p) := by
  rw [multihomogenizeChart, eval_eval₂]
  have comp : (eval x).comp C = RingHom.id A := by
    ext c
    simp
  rw [comp, eval₂_id]
  congr 1
  apply congrArg (fun f : σ ⊕ σ → A => eval f)
  funext i
  rcases i with i | i <;> cases h : reciprocal i <;> simp [semaevChartPair, h]

/-- On chart overlaps, each reciprocal coordinate change introduces the
corresponding inverse unit to degree `d`. This comparison holds in the
coordinate ring, before restricting to points over a field. -/
theorem eval_multihomogenizeChart_changeCharts (d : ℕ) (p : MvPolynomial σ A)
    (bounded : ∀ i, p.degreeOf i ≤ d) (reciprocal switch : σ → Bool)
    (x : σ → A) (u : σ → Aˣ) (unitsOnSwitched : ∀ i, switch i = true → x i = (u i : A)) :
    eval (fun i => if switch i then (↑((u i)⁻¹) : A) else x i)
      (multihomogenizeChart d p (fun i => if switch i then !(reciprocal i) else reciprocal i)) =
      (∏ i, (if switch i then (↑((u i)⁻¹) : A) else 1)^d) *
        eval x (multihomogenizeChart d p reciprocal) := by
  let s (i : σ) : A := if switch i then ↑((u i)⁻¹) else 1
  let w (i : σ) := semaevChartPair (reciprocal i) (x i)
  have pairs :
      (fun i => semaevChartPair (if switch i then !(reciprocal i) else reciprocal i)
        (if switch i then (↑((u i)⁻¹) : A) else x i)) =
      (fun i => (s i * (w i).1, s i * (w i).2)) := by
    funext i
    cases h : switch i
    · simp [h, s, w]
    · have value := unitsOnSwitched i h
      cases h' : reciprocal i <;> simp [h, h', s, w, semaevChartPair, value]
  simp only [eval_multihomogenizeChart, eval_multihomogenize]
  rw [pairs, homogeneousEval_scale d w s p bounded]

end HomogeneousEvaluation

section FrozenEvaluation

variable {F σ : Type*} [Field F] [Fintype σ]

/-- An infinite input reads the top coefficient in that axis. This holds
simultaneously for any chosen frozen axes. Other coordinates are untouched. -/
theorem homogeneousEval_frozenLeadingFace (d : ℕ) (z : σ → F×F)
    (p : MvPolynomial σ F) (bounded : ∀ i, p.degreeOf i ≤ d)
    (frozen : Finset σ) (infinity : ∀ i ∈ frozen, z i = (1,0)) :
    homogeneousEval d z p =
      homogeneousEval d (fun i : SliceExterior frozen => z i) (frozenLeadingFace p frozen d) := by
  rw [homogeneousEval_sum]
  unfold frozenLeadingFace
  rw [map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e supported
  by_cases full : onFrozenSourceFace frozen ∅ d e
  · rw [ite_eq_left full]
    simp only [sliceExteriorTerm, homogeneousEval_monomial]
    apply congrArg (fun a => p.coeff e * a)
    unfold homogeneousWeight
    rw [← Finset.prod_mul_prod_compl frozen]
    have frozenValue : ∏ i ∈ frozen, (z i).1 ^ e i * (z i).2 ^ (d-e i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [infinity i hi, full i hi (Finset.notMem_empty _), Nat.sub_self, one_pow, pow_zero, mul_one]
    rw [frozenValue, one_mul]
    exact Finset.prod_subtype (frozenᶜ) (fun _ => Finset.mem_compl)
      (fun i => (z i).1 ^ e i * (z i).2 ^ (d-e i))
  · rw [ite_eq_right full]
    unfold onFrozenSourceFace at full
    push Not at full
    obtain ⟨i, hi, _, less⟩ := full
    have le := (le_degreeOf_of_mem_support i supported).trans (bounded i)
    have pos : d-e i ≠ 0 := by omega
    have zero : (z i).1 ^ e i * (z i).2 ^ (d-e i) = 0 := by
      rw [infinity i hi]
      simp [zero_pow pos]
    unfold homogeneousWeight
    rw [Finset.prod_eq_zero (Finset.mem_univ i) zero, mul_zero]

end FrozenEvaluation

section SemaevEvaluation

universe u

variable {F : Type u} [Field F]

private theorem recursiveAtPow_homogeneousDegree (n m : ℕ)
    (W : WeierstrassCurve F) (t : F) (i : Fin (n+1)) :
    ((recursiveSemaevAt n W t)^m).degreeOf i ≤ m*2^n :=
  (degreeOf_pow_le i _ m).trans
    (Nat.mul_le_mul_left _ (recursiveSemaevAt_degreeOf_le n W t i))

private theorem homogeneousEval_recursiveAtPow_affine (n m : ℕ)
    (W : WeierstrassCurve F) (t : F) (z : Fin (n+1) → F×F)
    (affine : ∀ i, (z i).2 = 1) :
    homogeneousEval (m*2^n) z ((recursiveSemaevAt n W t)^m) =
      (recursiveSemaev n W (Fin.snoc z (t,1)))^m := by
  have shape : z = fun i => ((z i).1,1) :=
    funext (fun i => Prod.ext rfl (affine i))
  rw [shape, homogeneousEval_affine, map_pow, recursiveSemaevAt_eval_law]

private theorem binarySourceSplit (W : WeierstrassCurve F) (t : F) :
    splitSemaevAxisHom (0 : Fin 1) (recursiveSemaevAt 0 W t) =
      Polynomial.X - Polynomial.C (C t) := by
  rw [recursiveSemaevAt_zero, map_sub]
  change
    optionEquivLeft F _ (rename (Equiv.optionSubtypeNe (0 : Fin 1)).symm (X 0)) -
        optionEquivLeft F _ (rename (Equiv.optionSubtypeNe (0 : Fin 1)).symm (C t)) = _
  simp only [rename_X, Equiv.optionSubtypeNe_symm_self, optionEquivLeft_X_none,
    rename_C, optionEquivLeft_C]

private theorem homogeneousEval_binaryAtInfinity (m : ℕ) (W : WeierstrassCurve F) (t : F)
    (z : Fin 1 → F×F) (infinity : z 0 = (1,0)) :
    homogeneousEval (m*2^0) z ((recursiveSemaevAt 0 W t)^m) =
      (recursiveSemaev 0 W (Fin.snoc z (t,1)))^m := by
  classical
  have infinityAll (i : Fin 1) : z i = (1,0) := by
    rw [Subsingleton.elim i 0, infinity]
  rw [homogeneousEval_frozenLeadingFace _ _ _ (recursiveAtPow_homogeneousDegree 0 m W t)
    {0} (fun i _ => infinityAll i), frozenLeadingFace_singleton_eq_split]
  have top : (splitSemaevAxisHom (0 : Fin 1) ((recursiveSemaevAt 0 W t)^m)).coeff
      (m*2^0) = 1 := by
    rw [map_pow, binarySourceSplit]
    let g : Polynomial (MvPolynomial {i : Fin 1 // i ≠ 0} F) :=
      Polynomial.X - Polynomial.C (C t)
    have monic : (g^m).Monic := (Polynomial.monic_X_sub_C (C t)).pow m
    have degree : (g^m).natDegree = m := by
      rw [(Polynomial.monic_X_sub_C (C t)).natDegree_pow]
      simp
    have index : m*2^0 = (g^m).natDegree := by rw [degree, Nat.pow_zero, Nat.mul_one]
    change (g^m).coeff (m*2^0) = 1
    rw [index]
    exact monic
  rw [top, map_one]
  let : IsEmpty (SliceExterior ({0} : Finset (Fin 1))) :=
    ⟨fun i => i.property (Finset.mem_singleton.mpr (Subsingleton.elim i.val 0))⟩
  have one (axes : Fintype (SliceExterior ({0} : Finset (Fin 1)))) :
      @homogeneousEval F (SliceExterior ({0} : Finset (Fin 1))) _ axes
        (m*2^0) (fun i : SliceExterior ({0} : Finset (Fin 1)) => z i)
      (1 : MvPolynomial (SliceExterior ({0} : Finset (Fin 1))) F) = 1 := by
    let : Fintype (SliceExterior ({0} : Finset (Fin 1))) := axes
    rw [← (C : F →+* MvPolynomial (SliceExterior ({0} : Finset (Fin 1))) F).map_one,
      ← monomial_zero', homogeneousEval_monomial]
    simp [homogeneousWeight]
  rw [one]
  have binary : recursiveSemaev 0 W (Fin.snoc z (t,1)) = 1 := by
    change (Fin.snoc (α := fun _ => F×F) z (t,1) (0 : Fin 2)).1 *
      (Fin.snoc (α := fun _ => F×F) z (t,1) (1 : Fin 2)).2 -
      (Fin.snoc (α := fun _ => F×F) z (t,1) (0 : Fin 2)).2 *
      (Fin.snoc (α := fun _ => F×F) z (t,1) (1 : Fin 2)).1 = 1
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc by rfl, show (1 : Fin 2) = Fin.last 1 by rfl,
      Fin.snoc_castSucc, Fin.snoc_last, infinity]
    simp
  rw [binary, one_pow]

private theorem removeInputBeforeTarget {T : Type*} {r : ℕ} (xs : Fin (r+1) → T)
    (t : T) (i : Fin (r+1)) :
    (fun j => Fin.snoc (α := fun _ => T) xs t (i.castSucc.succAbove j)) =
      Fin.snoc (α := fun _ => T) (fun k => xs (i.succAbove k)) t := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i), Fin.snoc_last, Fin.snoc_last]
  | cast j =>
    rw [Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Homogenizing the target-specialized affine Semaev polynomial recovers
the recursive law on every choice of normalized projective input pairs.
The power statement lets successive infinite inputs be removed without
assuming the other inputs are finite or distinct. -/
theorem homogeneousEval_recursiveSemaevAt_pow (n m : ℕ) (W : WeierstrassCurve F)
    (t : F) (z : Fin (n+1) → F×F) (normal : ∀ i, normalizedSemaevPair (z i)) :
    homogeneousEval (m*2^n) z ((recursiveSemaevAt n W t)^m) =
      (recursiveSemaev n W (Fin.snoc z (t,1)))^m := by
  classical
  induction n generalizing m with
  | zero =>
    rcases normal 0 with affine | infinity
    · apply homogeneousEval_recursiveAtPow_affine 0 m W t z
      intro i
      have same : i = (0 : Fin 1) := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      rw [same]
      exact affine
    · exact homogeneousEval_binaryAtInfinity m W t z infinity
  | succ n ih =>
    by_cases affine : ∀ i, (z i).2 = 1
    · exact homogeneousEval_recursiveAtPow_affine (n+1) m W t z affine
    · push Not at affine
      obtain ⟨axis, offAffine⟩ := affine
      have infinity : z axis = (1,0) := (normal axis).resolve_left offAffine
      let lower : Fin (n+1) → F×F := fun i => z (axis.succAbove i)
      let axes := (remainingSemaevAxes axis).trans (sliceSingletonAxisEquiv axis)
      have samePair : (fun i : SliceExterior ({axis} : Finset (Fin (n+2))) => z i) ∘ axes = lower := rfl
      rw [homogeneousEval_frozenLeadingFace _ _ _ (recursiveAtPow_homogeneousDegree (n+1) m W t)
        {axis} (fun i hi => (Finset.mem_singleton.mp hi).symm ▸ infinity),
        frozenLeadingFace_recursiveSemaev_singleton, homogeneousEval_rename_withFintype, samePair]
      have degree : m*2^(n+1) = (2*m)*2^n := by
        rw [pow_succ]
        ring
      rw [degree, ih (2*m) lower (fun i => normal (axis.succAbove i))]
      let complete := Fin.snoc (α := fun _ => F×F) z (t,1)
      have completeNormal : ∀ i, normalizedSemaevPair (complete i) := by
        intro i
        induction i using Fin.lastCases with
        | last =>
          change normalizedSemaevPair (Fin.snoc (α := fun _ => F×F) z (t,1) (Fin.last (n+2)))
          rw [Fin.snoc_last]
          exact Or.inl rfl
        | cast i =>
          change normalizedSemaevPair (Fin.snoc (α := fun _ => F×F) z (t,1) i.castSucc)
          rw [Fin.snoc_castSucc]
          exact normal i
      have axisInfinity : complete axis.castSucc = (1,0) := by
        unfold complete
        rw [Fin.snoc_castSucc]
        exact infinity
      have update : Function.update complete axis.castSucc (1,0) = complete := by
        rw [← axisInfinity, Function.update_eq_self]
      have face := recursiveSemaevInfinityFace n W complete axis.castSucc completeNormal
      rw [update] at face
      change recursiveSemaev (n+1) W complete =
        (recursiveSemaev n W (fun j =>
          Fin.snoc (α := fun _ => F×F) z (t,1) (axis.castSucc.succAbove j)))^2 at face
      rw [removeInputBeforeTarget] at face
      change (recursiveSemaev n W (Fin.snoc lower (t,1)))^(2*m) =
        (recursiveSemaev (n+1) W complete)^m
      rw [face, pow_mul]

/-- The exact polynomial section evaluates to the projective recursive
Semaev law on the normalized inputs and any finite target. -/
theorem eval_multihomogenize_recursiveSemaevAt (n : ℕ) (W : WeierstrassCurve F) (t : F)
    (z : Fin (n+1) → F×F) (normal : ∀ i, normalizedSemaevPair (z i)) :
    eval (Sum.elim (fun i => (z i).1) (fun i => (z i).2))
      (multihomogenize (2^n) (recursiveSemaevAt n W t)) =
        recursiveSemaev n W (Fin.snoc z (t,1)) := by
  rw [eval_multihomogenize]
  simpa only [Nat.one_mul, pow_one] using homogeneousEval_recursiveSemaevAt_pow n 1 W t z normal

/-- The abscissa represented by a nonzero projective coordinate pair. -/
def normalizedSemaevAbscissa (z : F×F) : Option F :=
  if z.2 = 0 then none else some (z.1/z.2)

private theorem normalized_semaevProjectivePair (x : Option F) :
    normalizedSemaevPair (semaevProjectivePair x) := by
  cases x
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem snoc_semaevProjectivePair {r : ℕ} (x : Fin r → Option F) (t : Option F) :
    (fun i => semaevProjectivePair (Fin.snoc (α := fun _ => Option F) x t i)) =
      Fin.snoc (α := fun _ => F×F) (fun i => semaevProjectivePair (x i))
        (semaevProjectivePair t) := by
  funext i
  induction i using Fin.lastCases <;> simp

/-- Evaluation on the standard representative of any projective
abscissa tuple, with the target kept finite. -/
theorem eval_multihomogenize_semaevProjectivePairs (n : ℕ) (W : WeierstrassCurve F) (t : F)
    (x : Fin (n+1) → Option F) :
    eval (Sum.elim (fun i => (semaevProjectivePair (x i)).1)
        (fun i => (semaevProjectivePair (x i)).2))
      (multihomogenize (2^n) (recursiveSemaevAt n W t)) =
      recursiveSemaev n W (fun i => semaevProjectivePair
        (Fin.snoc (α := fun _ => Option F) x (some t) i)) := by
  rw [snoc_semaevProjectivePair]
  exact eval_multihomogenize_recursiveSemaevAt n W t (fun i => semaevProjectivePair (x i))
    (fun i => normalized_semaevProjectivePair (x i))

/-- A positive power of a source, homogenized to the corresponding degree,
has the same zero test on all standard projective representatives. -/
theorem eval_multihomogenize_recursiveSemaevAt_pow_zero_iff (n m : ℕ) (W : WeierstrassCurve F)
    (t : F) (x : Fin (n+1) → Option F) (positive : 0 < m) :
    let z := fun i => semaevProjectivePair (x i)
    let values := Sum.elim (fun i => (z i).1) (fun i => (z i).2)
    eval values (multihomogenize (m * 2^n) ((recursiveSemaevAt n W t)^m)) = 0 ↔
      eval values (multihomogenize (2^n) (recursiveSemaevAt n W t)) = 0 := by
  let z := fun i => semaevProjectivePair (x i)
  change eval (Sum.elim (fun i => (z i).1) (fun i => (z i).2)) _ = 0 ↔
    eval (Sum.elim (fun i => (z i).1) (fun i => (z i).2)) _ = 0
  rw [eval_multihomogenize, homogeneousEval_recursiveSemaevAt_pow n m W t z
    (fun i => normalized_semaevProjectivePair (x i))]
  rw [eval_multihomogenize_recursiveSemaevAt n W t z
    (fun i => normalized_semaevProjectivePair (x i))]
  exact pow_eq_zero_iff (Nat.ne_of_gt positive)

/-- Arbitrary representatives of a projective abscissa give the same
zero test. This covers reciprocal chart pairs `(1,v)` for every `v`. -/
theorem eval_multihomogenize_projective_zero_iff (n : ℕ) (W : WeierstrassCurve F) (t : F)
    (z : Fin (n+1) → F×F) (nonzero : ∀ i, z i ≠ (0,0)) :
    eval (Sum.elim (fun i => (z i).1) (fun i => (z i).2))
      (multihomogenize (2^n) (recursiveSemaevAt n W t)) = 0 ↔
      recursiveSemaev n W (fun i => semaevProjectivePair
        (Fin.snoc (α := fun _ => Option F) (fun j => normalizedSemaevAbscissa (z j)) (some t) i)) = 0 := by
  let x := fun i => normalizedSemaevAbscissa (z i)
  let w := fun i => semaevProjectivePair (x i)
  let scale := fun i => if (z i).2 = 0 then (z i).1 else (z i).2
  have scaleNe (i : Fin (n+1)) : scale i ≠ 0 := by
    by_cases z₂ : (z i).2 = 0
    · have z₁ : (z i).1 ≠ 0 := fun h => nonzero i (Prod.ext h z₂)
      simpa [scale, z₂] using z₁
    · simp [scale, z₂]
  have scaled :
      z = fun i => (scale i * (w i).1, scale i * (w i).2) := by
    funext i
    by_cases z₂ : (z i).2 = 0
    · apply Prod.ext
      · simp [scale, w, x, normalizedSemaevAbscissa, semaevProjectivePair, z₂]
      · simp [scale, w, x, normalizedSemaevAbscissa, semaevProjectivePair, z₂]
    · apply Prod.ext
      · simp [scale, w, x, normalizedSemaevAbscissa, semaevProjectivePair,
          z₂, mul_comm (z i).2]
      · simp [scale, w, x, normalizedSemaevAbscissa, semaevProjectivePair, z₂]
  have value := congrArg (fun a => homogeneousEval (2^n) a (recursiveSemaevAt n W t)) scaled
  have scalarNe : (∏ i, (scale i)^(2^n)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (scaleNe i))
  rw [eval_multihomogenize, value,
    homogeneousEval_scale _ _ _ _ (recursiveSemaevAt_degreeOf_le n W t), mul_eq_zero]
  rw [← eval_multihomogenize]
  exact (or_iff_right scalarNe).trans
    (by rw [show w = fun i => semaevProjectivePair (x i) by rfl,
      eval_multihomogenize_semaevProjectivePairs])

/-- The chart equation detects the signed-sum condition at every
geometric point of each chart, including reciprocal chart origins. -/
theorem eval_multihomogenizeChart_recursiveSemaevAt_zero_iff [IsAlgClosed F] [DecidableEq F]
    (n : ℕ) (W : WeierstrassCurve.Affine F) [W.IsElliptic] (t : F)
    (reciprocal : Fin (n+1) → Bool) (x : Fin (n+1) → F) :
    eval x (multihomogenizeChart (2^n) (recursiveSemaevAt n W t) reciprocal) = 0 ↔
      signedSumZero (W := W) (Fin.snoc (α := fun _ => Option F)
        (fun i => normalizedSemaevAbscissa (semaevChartPair (reciprocal i) (x i))) (some t)) := by
  rw [eval_multihomogenizeChart]
  have nonzero (i : Fin (n+1)) : semaevChartPair (reciprocal i) (x i) ≠ (0,0) := by
    cases h : reciprocal i <;> simp [semaevChartPair]
  exact (eval_multihomogenize_projective_zero_iff n W t _ nonzero).trans
    (recursiveSemaevZeroIffSignedSum n _)

end SemaevEvaluation

end

end SemaevLastFall
