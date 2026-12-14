import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace SemaevHermiteTaper

/-- The finite dyadic square sum in the Hermite precision estimate. -/
theorem sum_dyadic_squares (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : ℚ) + 1) ^ 2 / 2 ^ (j + 1)) =
      6 - ((n : ℚ) ^ 2 + 4 * n + 6) / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
    field_simp
    ring

/-- The tapered multiplicities decrease by at most `h * j` across `j` levels. -/
theorem taper_difference_ge (i j u : ℕ) (h : ℚ) (hh : 0 ≤ h) :
    -(h * j) ≤ h * ((u - (i + j) : ℕ) : ℚ) - h * ((u - i : ℕ) : ℚ) := by
  have hnat : u - i ≤ u - (i + j) + j := by omega
  have hrat : ((u - i : ℕ) : ℚ) ≤ ((u - (i + j) : ℕ) : ℚ) + j := by
    exact_mod_cast hnat
  have hscaled := mul_le_mul_of_nonneg_left hrat hh
  rw [mul_add] at hscaled
  linarith

/-- After grouping the complete residue grid by valuation, the normalized
valuation of the Hermite basis at zero loses at most `6 * h`. -/
theorem tapered_loss_ge (i n u : ℕ) (h : ℚ) (hh : 0 ≤ h) :
    -(6 * h) ≤ ∑ j ∈ Finset.range n,
      (((j : ℚ) + 1) / 2 ^ (j + 1)) *
        (h * ((u - (i + (j + 1)) : ℕ) : ℚ) - h * ((u - i : ℕ) : ℚ)) := by
  have hsum : (∑ j ∈ Finset.range n, ((j : ℚ) + 1) ^ 2 / 2 ^ (j + 1)) ≤ 6 := by
    rw [sum_dyadic_squares]
    exact sub_le_self _ (by positivity)
  calc
    -(6 * h) ≤ -(∑ j ∈ Finset.range n, ((j : ℚ) + 1) ^ 2 / 2 ^ (j + 1)) * h := by
      simpa only [neg_mul] using mul_le_mul_of_nonneg_right (neg_le_neg hsum) hh
    _ = ∑ j ∈ Finset.range n,
        (((j : ℚ) + 1) / 2 ^ (j + 1)) * -(h * ((j + 1 : ℕ) : ℚ)) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (taper_difference_ge i (j + 1) u h hh) (by positivity)

end SemaevHermiteTaper
