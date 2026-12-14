import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A nonzero kernel vector from a polynomial bank forces a maximal minor to vanish. -/

open scoped BigOperators
open Matrix Polynomial

namespace SemaevKrylovWitness

variable {K rows cols n : Type*} [Field K]
variable [Fintype rows] [Fintype cols] [Fintype n] [DecidableEq n]

omit [Fintype cols] in
private theorem exists_rank_minor (A : Matrix rows cols K) :
    ∃ (row : Fin A.rank → rows) (col : Fin A.rank → cols),
      Function.Injective col ∧ (A.submatrix row col).det ≠ 0 := by
  classical
  have hcolumns := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  rw [Matrix.finrank_span_range_col] at hcolumns
  obtain ⟨column, hcolumn, hspan, hindependent⟩ := hcolumns
  choose col hcol using hcolumn
  let B := A.submatrix id col
  have hBcol : B.col = column := funext hcol
  have hBrank : B.rank = A.rank := by
    rw [← Matrix.finrank_span_range_col, hBcol, hspan, Matrix.finrank_span_range_col]
  have hlines := Submodule.exists_fun_fin_finrank_span_eq K (Set.range B.row)
  rw [Matrix.finrank_span_range_row, hBrank] at hlines
  obtain ⟨line, hline, _, hlindependent⟩ := hlines
  choose row hrow using hline
  refine ⟨row, col, ?_, Matrix.nonsingular_iff_det_ne_zero.mp ?_⟩
  · intro j k eq
    apply hindependent.injective
    simp only [← hcol j, ← hcol k, eq]
  · apply Matrix.Nonsingular.of_linearIndependent_row
    rwa [show (A.submatrix row col).row = line from funext hrow]

/-- Matrix rank cannot increase when the indeterminate is specialized. -/
theorem rank_eval_le_generic (B : Matrix rows cols K[X]) (t : K) :
    (B.map (eval t)).rank ≤ (B.map (algebraMap K[X] (RatFunc K))).rank := by
  obtain ⟨row, col, _, hdet⟩ := exists_rank_minor (B.map (eval t))
  have hpolynomial : (B.submatrix row col).det ≠ 0 := by
    intro hzero
    apply hdet
    change ((B.map (evalRingHom t)).submatrix row col).det = 0
    rw [← RingHom.map_det_submatrix, hzero, map_zero]
  have hgeneric : ((B.map (algebraMap K[X] (RatFunc K))).submatrix row col).det ≠ 0 := by
    rw [← RingHom.map_det_submatrix]
    exact fun h => hpolynomial ((RatFunc.algebraMap_injective K) (h.trans (map_zero _).symm))
  have h := (B.map (algebraMap K[X] (RatFunc K))).rank_submatrix_le row col
  rwa [Matrix.rank_of_det_ne_zero hgeneric, Fintype.card_fin] at h

theorem natDegree_det_le_column_bounds (M : Matrix n n K[X]) (bound : n → ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ bound j) :
    M.det.natDegree ≤ ∑ j, bound j := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  calc
    _ ≤ (∏ i : n, M (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
      · rw [hsign, one_smul]
      · rw [hsign, Units.neg_smul, one_smul, Polynomial.natDegree_neg]
    _ ≤ ∑ i : n, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i : n, bound i := Finset.sum_le_sum fun i _ => h (σ i) i

/-- In a polynomial presentation of a finite relation algebra, a larger solution
fibre forces a rank drop. This counts all parameter values where rank drops. -/
theorem card_rank_drop_parameters_le (M : Matrix rows cols K[X]) (bound : cols → ℕ)
    (hdeg : ∀ i j, (M i j).natDegree ≤ bound j) (targets : Finset K)
    (hdrop : ∀ t ∈ targets, (M.map (eval t)).rank <
      (M.map (algebraMap K[X] (RatFunc K))).rank) :
    targets.card ≤ ∑ j, bound j := by
  classical
  let toRat : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  obtain ⟨row, col, hcol, hminor⟩ := exists_rank_minor (M.map toRat)
  let minor := (M.submatrix row col).det
  have hnonzero : minor ≠ 0 := by
    rw [← toRat.map_det_submatrix] at hminor
    change toRat minor ≠ 0 at hminor
    intro hzero
    exact hminor (hzero ▸ map_zero toRat)
  have hroot : targets.val ⊆ minor.roots := by
    intro t ht
    apply (Polynomial.mem_roots hnonzero).mpr
    change (evalRingHom t) minor = 0
    rw [show minor = (M.submatrix row col).det from rfl, RingHom.map_det_submatrix]
    by_contra heval
    have hsize := (M.map (evalRingHom t)).rank_submatrix_le row col
    rw [Matrix.rank_of_det_ne_zero heval, Fintype.card_fin] at hsize
    exact (not_lt_of_ge hsize) (hdrop t ht)
  refine (Polynomial.card_le_degree_of_subset_roots hroot).trans ?_
  refine (natDegree_det_le_column_bounds _ (bound ∘ col) (fun i j => hdeg (row i) (col j))).trans ?_
  simp only [Function.comp_apply]
  rw [← Finset.sum_image hcol.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- A larger split solution fibre forces the presentation rank to drop. -/
theorem fibre_rank_drop_of_new_index {idx : Type*} (generic specialized : Finset idx)
    {rg rs d : ℕ} (hg : generic.card + rg = d) (hs : specialized.card + rs = d)
    (hpersist : generic ⊆ specialized) (hnew : ∃ i ∈ specialized, i ∉ generic) :
    rs < rg := by
  have hgrowth := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hpersist).mpr hnew)
  omega

theorem rank_mul_lt_of_nonzero_image_in_ker (D : Matrix rows rows K)
    (B : Matrix rows cols K) (c : cols → K)
    (hnonzero : B *ᵥ c ≠ 0) (hker : D *ᵥ (B *ᵥ c) = 0) :
    (D * B).rank < B.rank := by
  let restrict := D.mulVecLin.comp B.mulVecLin.range.subtype
  have hrange : LinearMap.range restrict = LinearMap.range (D * B).mulVecLin := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_comp,
      Submodule.range_subtype]
  let v : B.mulVecLin.range := ⟨B *ᵥ c, ⟨c, rfl⟩⟩
  have hv : v ≠ 0 := fun h => hnonzero (congrArg Subtype.val h)
  have hvker : v ∈ LinearMap.ker restrict := hker
  have hdim : 0 < Module.finrank K (LinearMap.ker restrict) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro heq
    exact hv (by simpa [heq] using hvker)
  have hnullity := restrict.finrank_range_add_finrank_ker
  rw [hrange] at hnullity
  simp only [Matrix.finrank_range_mulVecLin] at hnullity
  omega

theorem card_kernel_parameters_le
    (D : Matrix rows rows K[X]) (B : Matrix rows cols K[X])
    (row : n → rows) (col : n → cols) (bound : n → ℕ)
    (hdeg : ∀ i j, ((D * B) (row i) (col j)).natDegree ≤ bound j)
    (hminor : ((D * B).submatrix row col).det ≠ 0)
    (hrank : ∀ t : K, (B.map (eval t)).rank ≤ Fintype.card n)
    (targets : Finset K)
    (hwitness : ∀ t ∈ targets, ∃ c : cols → K,
      B.map (eval t) *ᵥ c ≠ 0 ∧ D.map (eval t) *ᵥ (B.map (eval t) *ᵥ c) = 0) :
    targets.card ≤ ∑ j, bound j := by
  classical
  let minor := ((D * B).submatrix row col).det
  have hroot : targets.val ⊆ minor.roots := by
    intro t ht
    obtain ⟨c, hnonzero, hker⟩ := hwitness t ht
    apply (Polynomial.mem_roots hminor).mpr
    change (evalRingHom t) minor = 0
    rw [show minor = ((D * B).submatrix row col).det from rfl, RingHom.map_det_submatrix]
    by_contra heval
    have hsmall := rank_mul_lt_of_nonzero_image_in_ker _ _ c hnonzero hker
    have hlarge := (((D.map (eval t)) * (B.map (eval t))).rank_submatrix_le row col)
    have hmap : (D * B).map (evalRingHom t) = D.map (evalRingHom t) * B.map (evalRingHom t) :=
      Matrix.map_mul
    rw [hmap] at heval
    have heval' : (((D.map (eval t)) * (B.map (eval t))).submatrix row col).det ≠ 0 := heval
    rw [Matrix.rank_of_det_ne_zero heval'] at hlarge
    exact (not_lt_of_ge hlarge) (hsmall.trans_le (hrank t))
  exact (Polynomial.card_le_degree_of_subset_roots hroot).trans
    (natDegree_det_le_column_bounds _ bound hdeg)

/-- A generically invertible operator and a polynomial bank suffice for the kernel count.
The nonzero minor and its specialization rank bound are derived from generic rank. -/
theorem card_kernel_parameters_le_sum_column_bounds [DecidableEq rows]
    (D : Matrix rows rows K[X])
    (B : Matrix rows cols K[X]) (bound : cols → ℕ) (hinvertible : D.det ≠ 0)
    (hdeg : ∀ i j, ((D * B) i j).natDegree ≤ bound j)
    (targets : Finset K)
    (hwitness : ∀ t ∈ targets, ∃ c : cols → K,
      B.map (eval t) *ᵥ c ≠ 0 ∧ D.map (eval t) *ᵥ (B.map (eval t) *ᵥ c) = 0) :
    targets.card ≤ ∑ j, bound j := by
  classical
  let toRat : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  have hD : (D.map toRat).det ≠ 0 := by
    change (toRat.mapMatrix D).det ≠ 0
    rw [← toRat.map_det]
    exact fun h => hinvertible ((RatFunc.algebraMap_injective K) (h.trans (map_zero _).symm))
  have hgenericRank : ((D * B).map toRat).rank = (B.map toRat).rank := by
    rw [Matrix.map_mul]
    exact Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hD
  obtain ⟨row, col, hcol, hminor⟩ := exists_rank_minor ((D * B).map toRat)
  have hm : ((D * B).submatrix row col).det ≠ 0 := by
    rw [← toRat.map_det_submatrix] at hminor
    intro hzero
    apply hminor
    rw [hzero, map_zero]
  refine (card_kernel_parameters_le D B row col (bound ∘ col) (fun i j =>
    hdeg (row i) (col j)) hm (fun t => ?_) targets hwitness).trans ?_
  · rw [Fintype.card_fin, hgenericRank]
    exact rank_eval_le_generic B t
  · simp only [Function.comp_apply]
    rw [← Finset.sum_image hcol.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- Matrix columns of the successive powers of a diagonal operator on each fixed seed. -/
noncomputable def diagonalBank {seeds : Type*} (entry : rows → K[X]) (v : Matrix rows seeds K)
    (w : ℕ) : Matrix rows (seeds × Fin (w + 1)) K[X] :=
  fun i j => entry i ^ (j.2 : ℕ) * C (v i j.1)

/-- The kernel target count for a bank of quadratic diagonal multiplications. -/
theorem card_diagonal_bank_kernel_parameters_le [DecidableEq rows] {seeds : Type*}
    [Fintype seeds] (entry : rows → K[X]) (v : Matrix rows seeds K) (w : ℕ)
    (hnonzero : ∀ i, entry i ≠ 0) (hdegree : ∀ i, (entry i).natDegree ≤ 2)
    (targets : Finset K)
    (hwitness : ∀ t ∈ targets, ∃ c : seeds × Fin (w + 1) → K,
      (diagonalBank entry v w).map (eval t) *ᵥ c ≠ 0 ∧
      (diagonal entry).map (eval t) *ᵥ ((diagonalBank entry v w).map (eval t) *ᵥ c) = 0) :
    targets.card ≤ Fintype.card seeds * (w + 1) * (w + 2) := by
  have hdet : (diagonal entry).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hnonzero i)
  have hcol (i : rows) (j : seeds × Fin (w + 1)) :
      ((diagonal entry * diagonalBank entry v w) i j).natDegree ≤ 2 * (j.2.val + 1) := by
    rw [diagonal_mul, diagonalBank, ← mul_assoc, ← pow_succ']
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero, Nat.mul_comm 2]
    exact natDegree_pow_le_of_le _ (hdegree i)
  refine (card_kernel_parameters_le_sum_column_bounds _ _ _ hdet hcol targets hwitness).trans ?_
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, 2 * (k + 1)) = n * (n + 1) := by
    simp only [Nat.mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const_nat, Finset.card_range]
    rw [← Finset.mul_sum, Nat.mul_comm 2, Finset.sum_range_id_mul_two]
    cases n with
    | zero => simp
    | succ n =>
      simp
      ring
  have hsumFin := (Fin.sum_univ_eq_sum_range (fun k : ℕ => 2 * (k + 1)) (w + 1)).trans
    (hsum (w + 1))
  rw [Fintype.sum_prod_type]
  simp [hsumFin, Nat.mul_assoc, Nat.add_assoc]

end SemaevKrylovWitness
