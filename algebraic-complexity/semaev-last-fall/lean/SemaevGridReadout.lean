module

public import SemaevGridReduction
public import SemaevDeterminant

/-!
# The grid readouts in Section 6

The actual tensor of top Lagrange coefficients annihilates masked witnesses.
For this implication the source is an arbitrary polynomial. The construction
of a generically invertible stencil for the Semaev source is a separate step.
-/

@[expose] public section

namespace SemaevLastFall

open MvPolynomial
open scoped Matrix

noncomputable section

variable {F σ : Type*} [Field F] [DecidableEq F] [Fintype σ] [DecidableEq σ]

/-- The top coefficient in the basis polynomial for a single node. -/
def topLagrangeWeight (nodes : Finset F) (b : F) : F :=
  (Lagrange.basis nodes id b).coeff (nodes.card - 1)

theorem topLagrange_moment_eq_zero (nodes : Finset F) {e : ℕ}
    (low : e < nodes.card - 1) :
    ∑ b : ↥nodes, topLagrangeWeight nodes b * (b : F) ^ e = 0 := by
  have interp : (Polynomial.X : Polynomial F) ^ e =
      Lagrange.interpolate nodes id (fun b : F => b ^ e) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ (fun _ _ _ _ equal => equal)
    · simpa using (show e < nodes.card by omega)
    · simp
  classical
  rw [Finset.sum_coe_sort nodes (fun b => topLagrangeWeight nodes b * b ^ e)]
  have top := congrArg (fun p : Polynomial F => p.coeff (nodes.card - 1)) interp
  simp only [Polynomial.coeff_X_pow, ite_eq_right (show nodes.card - 1 ≠ e by omega),
    Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at top
  simpa [topLagrangeWeight, mul_comm] using top.symm

/-- A tensor product of top Lagrange coefficient functionals. The untested
axes in Section 6 carry singletons, whose top weight is one. -/
def tensorGridReadout (nodes : σ → Finset F) (f : (∀ i, ↥(nodes i)) → F) : F :=
  ∑ x, (∏ i, topLagrangeWeight (nodes i) (x i)) * f x

theorem tensorGridReadout_monomial (nodes : σ → Finset F) (e : σ →₀ ℕ) (c : F) :
    tensorGridReadout nodes (fun x => eval (fun i => (x i : F)) (monomial e c)) =
      c * ∏ i, ∑ b : ↥(nodes i), topLagrangeWeight (nodes i) b * (b : F) ^ e i := by
  simp only [tensorGridReadout, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_left_comm _ c, ← Finset.prod_mul_distrib, ← Finset.mul_sum, Fintype.prod_sum]

theorem tensorGridReadout_kills_mask (nodes : σ → Finset F) (tested : Finset σ)
    {H K : ℕ} (enoughAxes : K < tested.card) (wide : ∀ i ∈ tested, H ≤ (nodes i).card - 1)
    {q : MvPolynomial σ F} (masked : IsMasked H K q) :
    tensorGridReadout nodes (fun x => eval (fun i => (x i : F)) q) = 0 := by
  classical
  conv_lhs => arg 2; ext x; rw [q.as_sum, map_sum]
  simp_rw [tensorGridReadout, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e supports
  change tensorGridReadout nodes (fun x => eval (fun i => (x i : F)) (monomial e (q.coeff e))) = 0
  rw [tensorGridReadout_monomial]
  obtain ⟨axis, testedAxis, low⟩ : ∃ i ∈ tested, e i < H := by
    by_contra! allHigh
    have included : tested ⊆ largeAxes H e := fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, allHigh i hi⟩
    exact (not_le_of_gt enoughAxes) ((Finset.card_le_card included).trans (masked e supports))
  rw [Finset.prod_eq_zero (Finset.mem_univ axis)
    (topLagrange_moment_eq_zero (nodes axis) (low.trans_le (wide axis testedAxis))), mul_zero]

theorem tensorGridReadout_div_source_zero (grid : Finset F) (source row : MvPolynomial σ F)
    (nodes : σ → Finset F) (contained : ∀ i, nodes i ⊆ grid) (tested : Finset σ)
    {H K : ℕ} (enoughAxes : K < tested.card) (wide : ∀ i ∈ tested, H ≤ (nodes i).card - 1)
    (nonzero : ∀ x : ∀ i, ↥(nodes i), eval (fun i => (x i : F)) source ≠ 0)
    (witness : HasMaskedGridWitness grid source H K row) :
    tensorGridReadout nodes (fun x => eval (fun i => (x i : F)) row /
      eval (fun i => (x i : F)) source) = 0 := by
  obtain ⟨q, _, masked, equal⟩ := witness
  have quotient (x : ∀ i, ↥(nodes i)) : eval (fun i => (x i : F)) row /
      eval (fun i => (x i : F)) source = eval (fun i => (x i : F)) q := by
    have atNode := equal (fun i => (x i : F)) (fun i => contained i (x i).property)
    rw [map_mul] at atNode
    rw [← atNode, mul_comm, mul_div_cancel_right₀ _ (nonzero x)]
  simpa only [quotient] using tensorGridReadout_kills_mask nodes tested enoughAxes wide masked

/-- The readout of each normalized symmetric monomial of degree below `b`. -/
def gridReadoutMatrix {b : ℕ} (nodes : Fin b → σ → Finset F)
    (source : MvPolynomial σ F) : Matrix (Fin b) (Fin b) F := fun j k =>
  tensorGridReadout (nodes j) (fun x => (∑ i, (x i : F) ^ k.val) /
    eval (fun i => (x i : F)) source)

theorem gridReadoutMatrix_mulVec_coeff {b : ℕ} (nodes : Fin b → σ → Finset F)
    (source : MvPolynomial σ F) (a : Polynomial F) (short : a.natDegree < b) (j : Fin b) :
    (gridReadoutMatrix nodes source *ᵥ fun k => a.coeff k.val) j =
      tensorGridReadout (nodes j) (fun x => eval (fun i => (x i : F)) (symmetricReadout a) /
        eval (fun i => (x i : F)) source) := by
  have evalOnPow (v : F) : a.eval v = ∑ k : Fin b, a.coeff k.val * v ^ k.val := by
    rw [Polynomial.eval_eq_sum_range' short]
    exact (Fin.sum_univ_eq_sum_range (fun k => a.coeff k * v ^ k) b).symm
  simp only [Matrix.mulVec, dotProduct, gridReadoutMatrix, tensorGridReadout,
    symmetricReadout, map_sum, eval_eval₂_coordinate, evalOnPow]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A nonsingular readout matrix excludes every nonzero short symmetric
polynomial from the space of rows with masked witnesses. -/
theorem noMaskedGridWitness_of_readoutDet {b H K : ℕ} (grid : Finset F)
    (source : MvPolynomial σ F) (nodes : Fin b → σ → Finset F) (tested : Finset σ)
    (contained : ∀ j i, nodes j i ⊆ grid) (enoughAxes : K < tested.card)
    (wide : ∀ j, ∀ i ∈ tested, H ≤ (nodes j i).card - 1)
    (noRoot : ∀ j, ∀ x : ∀ i, ↥(nodes j i), eval (fun i => (x i : F)) source ≠ 0)
    (invertible : (gridReadoutMatrix nodes source).det ≠ 0) {a : Polynomial F}
    (aNe : a ≠ 0) (short : a.natDegree < b) :
    ¬ HasMaskedGridWitness grid source H K (symmetricReadout a) := by
  intro witness
  have annihilates : gridReadoutMatrix nodes source *ᵥ (fun k => a.coeff k.val) = 0 := by
    funext j
    rw [gridReadoutMatrix_mulVec_coeff nodes source a short]
    exact tensorGridReadout_div_source_zero grid source (symmetricReadout a) (nodes j)
      (contained j) tested enoughAxes (wide j) (noRoot j) witness
  have coeffs := Matrix.eq_zero_of_mulVec_eq_zero invertible annihilates
  apply aNe
  ext k
  by_cases hk : k < b
  · exact congrFun coeffs (⟨k, hk⟩ : Fin b)
  · simpa using Polynomial.coeff_eq_zero_of_natDegree_lt (show a.natDegree < k by omega)

end

section Clearing

variable {F I J : Type*} [Field F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- On the test's nonvanishing event, the cleared polynomial matrix is
the matrix of rational readouts multiplied by an invertible row scaling. -/
theorem clearedReadout_eq_diagonal_mul (source weights : I → J → F)
    (rows : I → J → I → F) (scale : I → F) (sourceNe : ∀ i j, source i j ≠ 0) :
    clearedReadout source (fun i j => scale i * weights i j) rows =
      Matrix.diagonal (fun i => scale i * ∏ j, source i j) *
        Matrix.of (fun i k => ∑ j, weights i j * (rows i j k / source i j)) := by
  ext i k
  rw [clearedReadout, Matrix.diagonal_mul, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have product := Finset.prod_erase_mul Finset.univ (source i) (Finset.mem_univ j)
  rw [← product]
  field_simp [sourceNe]

theorem clearedReadout_det_ne_zero_iff (source weights : I → J → F)
    (rows : I → J → I → F) (scale : I → F) (sourceNe : ∀ i j, source i j ≠ 0)
    (scaleNe : ∀ i, scale i ≠ 0) :
    (clearedReadout source (fun i j => scale i * weights i j) rows).det ≠ 0 ↔
      (Matrix.of (fun i k => ∑ j, weights i j * (rows i j k / source i j))).det ≠ 0 := by
  rw [clearedReadout_eq_diagonal_mul source weights rows scale sourceNe, Matrix.det_mul, Matrix.det_diagonal]
  have nonzero : (∏ i, scale i * ∏ j, source i j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (scaleNe i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => sourceNe i j)
  exact ⟨fun h zero => h (by rw [zero, mul_zero]), mul_ne_zero nonzero⟩

end Clearing

end SemaevLastFall
