module

public import SemaevCapped

/-!
# Coordinate support under shared-grid reduction

The normal representative constructed by grid interpolation can also be
obtained by reducing the powers in each monomial independently. This proves
the coordinatewise support estimate used by the support invariant.
-/

@[expose] public section

namespace SemaevLastFall

open MvPolynomial
open scoped BigOperators

noncomputable section

variable {F σ : Type*} [Field F] [Fintype σ] [DecidableEq F]

local notation "Row" => MvPolynomial σ F

omit [Fintype σ] in
private theorem degreeOf_axisInterpolant_of_ne (grid : Finset F) (i j : σ) (y : F)
    (different : j ≠ i) : (axisInterpolant grid i y).degreeOf j = 0 := by
  classical
  rw [axisInterpolant]
  apply Nat.eq_zero_of_le_zero
  apply (degreeOf_prod_le _ _ _).trans
  apply le_of_eq
  refine Finset.sum_eq_zero fun b _ => ?_
  apply Nat.eq_zero_of_le_zero
  apply (degreeOf_C_mul_le _ _ _).trans
  rw [sub_eq_add_neg]
  exact (degreeOf_add_le _ _ _).trans (by simp [degreeOf_X, different])

theorem degreeOf_gridInterpolant_le (grid : Finset F) (values : (σ → ↥grid) → F) (j : σ) :
    (gridInterpolant grid values).degreeOf j ≤ grid.card - 1 := by
  classical
  unfold gridInterpolant
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun y _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  calc
    _ ≤ ∑ i : σ, if j = i then grid.card - 1 else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : j = i
      · subst i
        simpa using (degreeOf_le_totalDegree (axisInterpolant grid j (y j)) j).trans
          (totalDegree_axisInterpolant_le grid j (y j))
      · simp [h, degreeOf_axisInterpolant_of_ne grid i j (y i) h]
    _ = grid.card - 1 := by simp

/-- The univariate interpolant of `X^e` on the grid. -/
def gridPower (grid : Finset F) (e : ℕ) : Polynomial F :=
  Lagrange.interpolate grid id (fun y => y ^ e)

omit [Fintype σ] in
theorem eval_gridPower (grid : Finset F) (e : ℕ) {y : F} (hy : y ∈ grid) :
    (gridPower grid e).eval y = y ^ e :=
  Lagrange.eval_interpolate_at_node (fun y => y ^ e) (fun _ _ _ _ h => h) hy

omit [Fintype σ] in
theorem gridPower_natDegree_le (grid : Finset F) (nonempty : grid.Nonempty) (e : ℕ) :
    (gridPower grid e).natDegree ≤ min e (grid.card - 1) := by
  have inj : Set.InjOn (id : F → F) grid := fun _ _ _ _ h => h
  have small : (gridPower grid e).natDegree < grid.card := by
    by_cases hz : gridPower grid e = 0
    · simpa [hz] using nonempty.card_pos
    exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr (Lagrange.degree_interpolate_lt _ inj)
  apply le_min _ (by omega)
  by_cases fits : e < grid.card
  · have poly : (Polynomial.X : Polynomial F)^e = gridPower grid e := by
      refine Lagrange.eq_interpolate_of_eval_eq (fun y : F => y ^ e) inj ?_ ?_
      · simpa using fits
      · intro y _
        simp
    rw [← poly]
    simp
  · omega

omit [Fintype σ] [DecidableEq F] in
theorem degreeOf_eval₂_coordinate_le [DecidableEq σ] (a : Polynomial F) (i j : σ) :
    (a.eval₂ C (X i)).degreeOf j ≤ if j = i then a.natDegree else 0 := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n hn =>
    (degreeOf_C_mul_le _ _ _).trans ?_)
  by_cases h : j = i
  · subst j
    simpa using Polynomial.le_natDegree_of_mem_supp n hn
  · simp [h, degreeOf_X_pow_of_ne n h]

/-- Reduce the powers of a monomial separately in each coordinate. -/
def reducedMonomial (grid : Finset F) (exponents : σ →₀ ℕ) : Row :=
  ∏ i : σ, (gridPower grid (exponents i)).eval₂ C (X i)

theorem degreeOf_reducedMonomial_le (grid : Finset F) (nonempty : grid.Nonempty)
    (exponents : σ →₀ ℕ) (j : σ) :
    (reducedMonomial grid exponents).degreeOf j ≤ min (exponents j) (grid.card - 1) := by
  classical
  unfold reducedMonomial
  apply (degreeOf_prod_le _ _ _).trans
  calc
    _ ≤ ∑ i : σ, if j = i then (gridPower grid (exponents i)).natDegree else 0 :=
      Finset.sum_le_sum fun i _ => degreeOf_eval₂_coordinate_le _ _ _
    _ = (gridPower grid (exponents j)).natDegree := by simp
    _ ≤ _ := gridPower_natDegree_le grid nonempty _

theorem eval_reducedMonomial (grid : Finset F) (exponents : σ →₀ ℕ) (x : σ → F)
    (onGrid : ∀ i, x i ∈ grid) :
    eval x (reducedMonomial grid exponents) = eval x (monomial exponents (1 : F)) := by
  rw [reducedMonomial, map_prod, eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact Finset.prod_congr rfl fun i _ => (eval_eval₂_coordinate _ _ _).trans
    (eval_gridPower grid _ (onGrid i))

omit [DecidableEq F] in
/-- An interpolant is unique among rows of individual degree below the grid size. -/
theorem eq_of_degreeOf_lt_of_eval_eq (grid : Finset F) (f g : Row)
    (smallF : ∀ i, f.degreeOf i < grid.card) (smallG : ∀ i, g.degreeOf i < grid.card)
    (equal : ∀ x : σ → F, (∀ i, x i ∈ grid) → eval x f = eval x g) : f = g := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ : σ => grid)
  · intro i
    rw [sub_eq_add_neg]
    exact (degreeOf_add_le _ _ _).trans_lt (by simpa using max_lt (smallF i) (smallG i))
  · intro x hx
    rw [map_sub, equal x hx, sub_self]

/-- The normal form can be calculated by reducing each monomial separately. -/
theorem gridNormal_eq_sum_reducedMonomials (grid : Finset F) (nonempty : grid.Nonempty) (f : Row) :
    gridNormal grid f = ∑ e ∈ f.support, C (f.coeff e) * reducedMonomial grid e := by
  classical
  apply eq_of_degreeOf_lt_of_eval_eq grid
  · intro i
    exact (degreeOf_gridInterpolant_le grid _ i).trans_lt (by have := nonempty.card_pos; omega)
  · intro i
    refine (degreeOf_sum_le _ _ _).trans_lt (Finset.sup_lt_iff (by simpa using nonempty.card_pos) |>.mpr ?_)
    intro e _
    exact ((degreeOf_C_mul_le _ _ _).trans ((degreeOf_reducedMonomial_le grid nonempty _ _).trans
      (min_le_right _ _))).trans_lt (by have := nonempty.card_pos; omega)
  · intro x hx
    rw [eval_gridNormal grid f x hx, map_sum]
    calc
      eval x f = eval x (∑ e ∈ f.support, monomial e (f.coeff e)) := congrArg (eval x) f.as_sum
      _ = ∑ e ∈ f.support, eval x (monomial e (f.coeff e)) := map_sum (eval x) _ _
      _ = _ := Finset.sum_congr rfl fun e _ => by
        rw [map_mul, eval_C, eval_reducedMonomial grid e x hx]
        simp only [eval_monomial, one_mul]

/-- For every monomial present after grid reduction there is an input term
whose exponent at each coordinate is at least as large. -/
theorem support_gridNormal_le (grid : Finset F) (nonempty : grid.Nonempty) (f : Row)
    {out : σ →₀ ℕ} (member : out ∈ (gridNormal grid f).support) :
    ∃ e ∈ f.support, ∀ i, out i ≤ e i := by
  classical
  rw [gridNormal_eq_sum_reducedMonomials grid nonempty f, mem_support_iff, coeff_sum] at member
  obtain ⟨e, he, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero member
  refine ⟨e, he, fun i => ?_⟩
  exact (le_degreeOf_of_mem_support i (mem_support_iff.mpr term)).trans
    ((degreeOf_C_mul_le _ _ _).trans ((degreeOf_reducedMonomial_le grid nonempty _ _).trans
      (min_le_left _ _)))

theorem totalDegree_gridNormal_le_input (grid : Finset F) (nonempty : grid.Nonempty) (f : Row) :
    (gridNormal grid f).totalDegree ≤ f.totalDegree := by
  classical
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun e he => ?_
  obtain ⟨d, hd, exponents⟩ := support_gridNormal_le grid nonempty f he
  apply le_trans _ (Finset.le_sup hd)
  change e.sum (fun _ n => n) ≤ d.sum (fun _ n => n)
  rw [Finsupp.sum_fintype e (fun _ n => n) (fun _ => rfl),
    Finsupp.sum_fintype d (fun _ n => n) (fun _ => rfl)]
  exact Finset.sum_le_sum fun i _ => exponents i

theorem gridNormal_eq_of_eval_eq (grid : Finset F) (nonempty : grid.Nonempty) (f g : Row)
    (equal : ∀ x : σ → F, (∀ i, x i ∈ grid) → eval x f = eval x g) :
    gridNormal grid f = gridNormal grid g := by
  have gridSize := nonempty.card_pos
  apply eq_of_degreeOf_lt_of_eval_eq grid
  · intro i
    exact (degreeOf_gridInterpolant_le grid _ i).trans_lt (by omega)
  · intro i
    exact (degreeOf_gridInterpolant_le grid _ i).trans_lt (by omega)
  · intro x hx
    simpa only [eval_gridNormal grid _ x hx] using equal x hx

/-- Every supported monomial has at most `K` exponents at least `H`. -/
def IsMasked (H K : ℕ) (q : Row) : Prop :=
  ∀ e ∈ q.support, (largeAxes H e).card ≤ K

omit [DecidableEq F] in
private theorem isMasked_zero (H K : ℕ) : IsMasked H K (0 : Row) := by
  simp [IsMasked]

omit [DecidableEq F] in
private theorem isMasked_one (H K : ℕ) (positive : 0 < H) : IsMasked H K (1 : Row) := by
  classical
  intro e he
  have zero : e = 0 := by simpa using he
  subst e
  simp [largeAxes, show ¬ H ≤ 0 by omega]

omit [DecidableEq F] in
theorem isMasked_add {H K : ℕ} {q r : Row} (hq : IsMasked H K q) (hr : IsMasked H K r) :
    IsMasked H K (q + r) := by
  classical
  intro e he
  exact (Finset.mem_union.mp (support_add he)).elim (hq e) (hr e)

omit [DecidableEq F] in
theorem isMasked_smul {H K : ℕ} {q : Row} (a : F) (h : IsMasked H K q) :
    IsMasked H K (a • q) :=
  fun e he => h e (support_smul he)

/-- A coordinate multiplication and its legal normal reduction change the
threshold from `C` to `C+1`, as in the end of Section 5. -/
theorem isMasked_gridNormal_X_mul (grid : Finset F) (nonempty : grid.Nonempty) (i : σ)
    {q : Row} {C K : ℕ} (near : IsMasked C K q) :
    IsMasked (C+1) K (gridNormal grid (X i * q)) := by
  classical
  intro out ho
  obtain ⟨intermediate, hi, lower⟩ := support_gridNormal_le grid nonempty _ ho
  rw [mul_comm, support_mul_X] at hi
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hi
  apply coordinateStepPreservesMask e out C K (near e he)
  intro j
  apply (lower j).trans
  simp [Finsupp.single_apply]
  split <;> omega

/-- The property of a normal masked source witness in the actual grid algebra. -/
def HasMaskedGridWitness (grid : Finset F) (source : Row) (H K : ℕ) (row : Row) : Prop :=
  ∃ q : Row, (∀ i, q.degreeOf i < grid.card) ∧ IsMasked H K q ∧
    ∀ x : σ → F, (∀ i, x i ∈ grid) → eval x (source * q) = eval x row

/-- The support invariant on actual polynomials. The input `coefficientTest`
is the low-row implication in Lemma 4, which must be supplied by the
cohomological injectivity argument. -/
theorem hasMaskedGridWitness_of_mem_cappedSpace (grid : Finset F) (nonempty : grid.Nonempty)
    (source : Row) (cap C K : ℕ)
    (coefficientTest : ∀ q : Row, (∀ i, q.degreeOf i < grid.card) → IsMasked (C+1) K q →
      (gridNormal grid (source * q)).totalDegree ≤ cap → IsMasked C K q)
    {row : Row} (paid : row ∈ cappedSpace (sharedGridSystem grid source) cap) :
    HasMaskedGridWitness grid source (C+1) K row := by
  rw [cappedSpace_eq_coordinateSpace] at paid
  change Derivable (cappedSeeds (sharedGridSystem grid source) cap)
    (fun i f => (X i * f).totalDegree ≤ cap) (fun i => LinearMap.mulLeft F (X i)) row at paid
  have positive : 0 < grid.card := nonempty.card_pos
  induction paid with
  | seed seed =>
      rcases Set.mem_insert_iff.mp seed with rfl | seed
      · exact ⟨0, fun _ => by simpa using positive, isMasked_zero _ _, by simp⟩
      rcases Set.mem_insert_iff.mp seed.1 with rfl | equation
      · exact ⟨1, fun _ => by simpa using positive, isMasked_one _ _ (by omega), by simp⟩
      obtain ⟨i, rfl⟩ := equation
      refine ⟨0, fun _ => by simpa using positive, isMasked_zero _ _, fun x hx => ?_⟩
      simp [eval_gridEquation_eq_zero grid x i (hx i)]
  | add _ _ hl hr =>
      obtain ⟨q, qnormal, qmask, qeval⟩ := hl
      obtain ⟨r, rnormal, rmask, reval⟩ := hr
      refine ⟨q+r, fun i => (degreeOf_add_le i _ _).trans_lt (max_lt (qnormal i) (rnormal i)),
        isMasked_add qmask rmask, fun x hx => ?_⟩
      simp [mul_add, qeval x hx, reval x hx]
  | smul a _ ih =>
      obtain ⟨q, normal, mask, equal⟩ := ih
      refine ⟨a • q, fun i => ?_, isMasked_smul a mask, fun x hx => ?_⟩
      · rw [smul_eq_C_mul]
        exact (degreeOf_C_mul_le _ _ _).trans_lt (normal i)
      · calc
          eval x (source * (a • q)) = a * eval x (source * q) := by
            simp [map_mul, smul_eval]
          _ = _ := by rw [equal x hx, smul_eval]
  | @mul i f _ prior ih =>
      obtain ⟨q, normal, masked, equal⟩ := ih
      have fpaid : f ∈ coordinateSpace (sharedGridSystem grid source) cap := prior
      rw [← cappedSpace_eq_coordinateSpace] at fpaid
      have short : (gridNormal grid (source * q)).totalDegree ≤ cap := by
        rw [gridNormal_eq_of_eval_eq grid nonempty (source * q) f equal]
        exact (totalDegree_gridNormal_le_input grid nonempty f).trans
          (totalDegree_le_of_mem_cappedSpace fpaid)
      refine ⟨gridNormal grid (X i * q), fun j =>
        (degreeOf_gridInterpolant_le grid _ j).trans_lt (by omega),
        isMasked_gridNormal_X_mul grid nonempty i (coefficientTest q normal masked short),
        fun x hx => ?_⟩
      change eval x (source * gridNormal grid (X i * q)) = eval x (X i * f)
      rw [map_mul, eval_gridNormal grid _ x hx, ← map_mul, ← mul_assoc, mul_comm source (X i),
        mul_assoc, map_mul, equal x hx, ← map_mul]

end

end SemaevLastFall
