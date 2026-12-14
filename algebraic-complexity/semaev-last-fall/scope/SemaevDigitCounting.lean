import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace SemaevDigitCounting

theorem sum_lt_indicator (bound weight : ℕ) (hweight : weight ≤ bound) :
    (∑ z : Fin bound, if z.val < weight then 1 else 0) = weight := by
  rw [Fin.sum_univ_eq_sum_range (fun z : ℕ => if z < weight then (1 : ℕ) else 0),
    ← Finset.sum_filter]
  have hfilter : ((Finset.range bound).filter (· < weight)) = Finset.range weight := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hz => ⟨lt_of_lt_of_le hz hweight, hz⟩⟩
  simp [hfilter]

/-- In a digit-coefficient contraction, each local weight can be counted by
adding an independent bounded integer and checking it against that weight. -/
theorem weighted_coefficient_eq_boolean_count
    {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype C]
    (bound : V → ℕ) (weight : E → (V → C) → V → ℕ)
    (allowed : (V → C) → Prop) [DecidablePred allowed]
    (hweight : ∀ bits choices v, weight bits choices v ≤ bound v) :
    (∑ bits : E, ∑ choices : V → C,
      if allowed choices then ∏ v, weight bits choices v else 0) =
    ∑ bits : E, ∑ choices : V → C, ∑ zs : ∀ v, Fin (bound v),
      if allowed choices ∧ (∀ v, (zs v).val < weight bits choices v) then 1 else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro bits _
  apply Finset.sum_congr rfl
  intro choices _
  by_cases hc : allowed choices
  · simp only [hc, ite_true, true_and]
    calc
      (∏ v, weight bits choices v) = ∏ v, ∑ z : Fin (bound v),
          if z.val < weight bits choices v then (1 : ℕ) else 0 := by
        apply Finset.prod_congr rfl
        intro v _
        exact (sum_lt_indicator _ _ (hweight bits choices v)).symm
      _ = _ := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro zs _
        by_cases hz : ∀ v, (zs v).val < weight bits choices v
        · simp [hz]
        · rw [ite_eq_right hz]
          push Not at hz
          obtain ⟨v, hv⟩ := hz
          exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right (not_lt.mpr hv))
  · simp [hc]

end SemaevDigitCounting
