import SemaevGridReduction
import LWEImports

/-!
# Formal steps for the ternary LWE proof-size restriction

Restriction is followed by normalization on the added grid. The support
bound supplies the cap, and normalization can be paid with capped rows.
-/

namespace TernaryLWEProofSize

open MvPolynomial SemaevLastFall

noncomputable section

variable {F σ τ : Type*} [Field F] [Fintype τ] [DecidableEq F]

local notation "Row" => MvPolynomial τ F

theorem totalDegree_normal_of_small_support (grid : Finset F) (nonempty : grid.Nonempty)
    (p : Row) (s : ℕ) (bounded : ∀ a ∈ p.support, a.support.card ≤ s) :
    (gridNormal grid p).totalDegree ≤ s * (grid.card - 1) := by
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro e he
  obtain ⟨a, ha, below⟩ := support_gridNormal_le grid nonempty p he
  have support_le : e.support ⊆ a.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro hz
    exact hi (Nat.eq_zero_of_le_zero (hz ▸ below i))
  have exponents (i : τ) : e i ≤ grid.card - 1 :=
    (le_degreeOf_of_mem_support i he).trans (degreeOf_gridInterpolant_le grid _ i)
  change ∑ i ∈ e.support, e i ≤ _
  calc
    _ ≤ ∑ _i ∈ e.support, (grid.card - 1) := Finset.sum_le_sum fun i _ => exponents i
    _ = e.support.card * (grid.card - 1) := by simp
    _ ≤ s * (grid.card - 1) :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card support_le).trans (bounded a ha))

theorem gridNormal_mem_of_mem {inputs : Set Row} {cap : ℕ} (grid : Finset F)
    (nonempty : grid.Nonempty) (gridFits : grid.card ≤ cap)
    (equations : ∀ i, gridEquation grid i ∈ inputs)
    {p : Row} (paid : p ∈ cappedSpace inputs cap) :
    gridNormal grid p ∈ cappedSpace inputs cap := by
  have hp := totalDegree_le_of_mem_cappedSpace paid
  have hnormal := (totalDegree_gridNormal_le_input grid nonempty p).trans hp
  have correction : gridNormal grid p - p ∈ cappedSpace inputs cap := by
    apply mem_cappedSpace_of_eval_grid_eq_zero grid nonempty equations gridFits
    · exact (totalDegree_sub _ _).trans (max_le hnormal hp)
    · intro x hx
      rw [map_sub, eval_gridNormal grid p x hx, sub_self]
  simpa only [sub_add_cancel] using Submodule.add_mem _ correction paid

private theorem normal_add (grid : Finset F) (nonempty : grid.Nonempty) (p q : Row) :
    gridNormal grid (p + q) = gridNormal grid p + gridNormal grid q := by
  have small (f : Row) (i : τ) : (gridNormal grid f).degreeOf i < grid.card :=
    (degreeOf_gridInterpolant_le grid _ i).trans_lt (by have := nonempty.card_pos; omega)
  refine eq_of_degreeOf_lt_of_eval_eq grid _ _ (small _) ?_ ?_
  · intro i
    exact (degreeOf_add_le _ _ _).trans_lt (max_lt (small p i) (small q i))
  · intro x hx
    simp only [eval_gridNormal grid _ x hx, map_add]

private theorem normal_smul (grid : Finset F) (nonempty : grid.Nonempty) (a : F) (p : Row) :
    gridNormal grid (a • p) = a • gridNormal grid p := by
  rw [smul_eq_C_mul, smul_eq_C_mul]
  have small (f : Row) (i : τ) : (gridNormal grid f).degreeOf i < grid.card :=
    (degreeOf_gridInterpolant_le grid _ i).trans_lt (by have := nonempty.card_pos; omega)
  refine eq_of_degreeOf_lt_of_eval_eq grid _ _ (small _) ?_ ?_
  · intro i
    exact (degreeOf_C_mul_le _ _ _).trans_lt (small p i)
  · intro x hx
    simp only [eval_gridNormal grid _ x hx, map_mul, eval_C]

/-- Each variable can be replaced by a normalized polynomial of bounded
degree. Paying for the product and its normal reduction at the same cap
allows repeated reuse, including multiplication by auxiliary variables. -/
theorem restricted_normal_derivation {source : Set (MvPolynomial σ F)} {target : Set Row}
    {cap stepDegree : ℕ} (project : MvPolynomial σ F →ₐ[F] Row)
    (grid : Finset F) (nonempty : grid.Nonempty) (gridFits : grid.card ≤ cap)
    (equations : ∀ i, gridEquation grid i ∈ target)
    (coordinates : ∀ i, (gridNormal grid (project (X i))).totalDegree ≤ stepDegree)
    (seeds : ∀ p ∈ source, gridNormal grid (project p) ∈ cappedSpace target cap)
    {p : MvPolynomial σ F}
    (proof : Derivable source
      (fun (_ : σ) row => (gridNormal grid (project row)).totalDegree + stepDegree ≤ cap)
      (fun i => LinearMap.mulLeft F (X i)) p) :
    gridNormal grid (project p) ∈ cappedSpace target cap := by
  induction proof with
  | seed h => exact seeds _ h
  | add _ _ hleft hright =>
      rw [map_add, normal_add grid nonempty]
      exact (cappedSpace target cap).add_mem hleft hright
  | smul a _ hrow =>
      rw [map_smul, normal_smul grid nonempty]
      exact (cappedSpace target cap).smul_mem a hrow
  | @mul i row room _ hrow =>
      simp only [LinearMap.mulLeft_apply, map_mul]
      have hdegree : (gridNormal grid (project (X i)) *
          gridNormal grid (project row)).totalDegree ≤ cap := by
        have hprod := totalDegree_mul (gridNormal grid (project (X i)))
          (gridNormal grid (project row))
        have hu := coordinates i
        omega
      have hpaid := mul_mem_cappedSpace hrow hdegree
      have hsame : gridNormal grid (project (X i) * project row) =
          gridNormal grid
            (gridNormal grid (project (X i)) * gridNormal grid (project row)) := by
        apply gridNormal_eq_of_eval_eq grid nonempty
        intro x hx
        simp only [map_mul, eval_gridNormal grid _ x hx]
      rw [hsame]
      exact gridNormal_mem_of_mem grid nonempty gridFits equations hpaid

section MaskCounting

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev keepPattern (s : Finset ι) : Type _ :=
  {mask : ι → Bool // ∀ i ∈ s, mask i = true}

private def keepPatternEquiv (s : Finset ι) :
    keepPattern s ≃ ({ i : ι // i ∉ s } → Bool) where
  toFun mask i := mask.1 i.1
  invFun remainder :=
    ⟨fun i => if hi : i ∈ s then true else remainder ⟨i, hi⟩, by
      intro i hi
      simp [hi]⟩
  left_inv mask := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ s
    · simp [h, mask.2 i h]
    · simp [h]
  right_inv remainder := by
    funext i
    simp [i.2]

/-- Keeping all variables of a fixed support fixes one independent bit per
variable. The result is a cardinality identity, before dividing by the total
number of masks. -/
theorem card_keepPattern (s : Finset ι) :
    Fintype.card (keepPattern s) = 2 ^ (Fintype.card ι - s.card) := by
  rw [Fintype.card_congr (keepPatternEquiv s), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl]
  simp

private def masksKeeping (s : Finset ι) : Finset (ι → Bool) :=
  Finset.univ.filter fun mask => ∀ i ∈ s, mask i = true

private theorem card_masksKeeping (s : Finset ι) :
    (masksKeeping s).card = 2 ^ (Fintype.card ι - s.card) := by
  have hcard : Fintype.card (keepPattern s) = (masksKeeping s).card :=
    Fintype.card_of_subtype _ (by intro mask; simp [masksKeeping])
  rw [← hcard, card_keepPattern]

/-- The counting argument keeps one target support while killing every large
support, even after excluding a specified set of unusable restrictions. -/
theorem exists_mask_retaining_target
    (target : Finset ι) (large : Finset (Finset ι)) (unusable : Finset (ι → Bool)) (k : ℕ)
    (largeFits : ∀ s ∈ large, k ≤ s.card)
    (small : unusable.card + large.card * 2 ^ (Fintype.card ι - k) <
      2 ^ (Fintype.card ι - target.card)) :
    ∃ mask : ι → Bool, mask ∉ unusable ∧ (∀ i ∈ target, mask i = true) ∧
      ∀ s ∈ large, ¬ (∀ i ∈ s, mask i = true) := by
  have largeCount : (large.biUnion masksKeeping).card ≤
      large.card * 2 ^ (Fintype.card ι - k) := by
    apply Finset.card_biUnion_le_card_mul
    intro s hs
    rw [card_masksKeeping]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.sub_le_sub_left (largeFits s hs) (Fintype.card ι))
  have badCount : (unusable ∪ large.biUnion masksKeeping).card <
      (masksKeeping target).card := by
    rw [card_masksKeeping]
    exact ((Finset.card_union_le _ _).trans (Nat.add_le_add_left largeCount _)).trans_lt small
  obtain ⟨mask, htarget, hbad⟩ := Finset.not_subset.mp
    (fun h => (not_le_of_gt badCount) (Finset.card_le_card h))
  refine ⟨mask, fun h => hbad (Finset.mem_union.mpr (Or.inl h)), ?_, ?_⟩
  · simpa [masksKeeping] using htarget
  · intro s hs hkept
    apply hbad
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨s, hs, by simpa [masksKeeping] using hkept⟩))

end MaskCounting

end

end TernaryLWEProofSize
