import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! In a fixed relation bank, arbitrary choice of a valid row combination cannot
isolate a challenge that varies on the common set of lifts. -/

open scoped BigOperators

namespace SemaevLangBankRecovery

variable {K states rows factors : Type*} [Field K] [Fintype rows] [Fintype factors]

theorem universal_rows_cannot_isolate
    (challenge : states → K) (factor : factors → states → K)
    (head rhs weight : rows → K) (matrix : rows → factors → K)
    (huniversal : ∀ i s, head i * challenge s + ∑ j, matrix i j * factor j s = rhs i)
    (heliminate : ∀ j, ∑ i, weight i * matrix i j = 0)
    {a b : states} (hdifferent : challenge a ≠ challenge b) :
    ∑ i, weight i * head i = 0 := by
  have hcombine (s : states) :
      (∑ i, weight i * head i) * challenge s = ∑ i, weight i * rhs i := by
    calc
      _ = (∑ i, weight i * head i) * challenge s +
          ∑ j, (∑ i, weight i * matrix i j) * factor j s := by simp [heliminate]
      _ = ∑ i, weight i * (head i * challenge s + ∑ j, matrix i j * factor j s) := by
        simp only [Finset.sum_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
        congr 1
        exact Finset.sum_comm
      _ = _ := by simp only [huniversal]
  have ha := hcombine a
  rw [← hcombine b, ← sub_eq_zero, ← mul_sub] at ha
  exact (mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hdifferent)

/-- Verified differences and one baseline row of nonzero coefficient sum
determine all factor logarithms. -/
theorem differences_and_baseline_determine
    (x y w : factors → K) (ref : factors)
    (hdiff : ∀ j, x j - x ref = y j - y ref)
    (hbase : ∑ j, w j * x j = ∑ j, w j * y j)
    (hweight : ∑ j, w j ≠ 0) : x = y := by
  have hconst (j : factors) : x j - y j = x ref - y ref := by
    linear_combination hdiff j
  have hmul : (∑ j, w j) * (x ref - y ref) = 0 := by
    calc
      _ = ∑ j, w j * (x ref - y ref) := Finset.sum_mul _ _ _
      _ = ∑ j, w j * (x j - y j) := by
        exact Finset.sum_congr rfl (fun j _ => congrArg (w j * ·) (hconst j).symm)
      _ = 0 := by simp only [mul_sub, Finset.sum_sub_distrib, hbase, sub_self]
  have href : x ref - y ref = 0 := (mul_eq_zero.mp hmul).resolve_left hweight
  funext j
  exact sub_eq_zero.mp ((hconst j).trans href)

end SemaevLangBankRecovery
