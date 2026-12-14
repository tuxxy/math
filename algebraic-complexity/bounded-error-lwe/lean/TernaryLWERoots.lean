import TernaryLWEGrowing

/-! Translate the three integer inequalities into the stated real
degree scales. The three roots are written as powers 1/4, 1/9, 1/7. -/
namespace TernaryLWE
noncomputable section

def root (d : ℕ) (x y : ℝ) := (x/y) ^ ((d : ℝ)⁻¹)

def magnitude (n m : ℕ) : ℝ :=
  max (root 4 ((n : ℝ)^2) m)
    (max (root 9 ((n : ℝ)^3) m) (root 7 ((n : ℝ)^3) (m * (Real.log n)^2)))

def cutoff (a : ℝ) (n m : ℕ) : ℕ := ⌊a * magnitude n m⌋₊

def constant (H : ℕ) : ℝ := (4 * (slack H : ℝ))⁻¹

variable {n m H D : ℕ}

theorem log_bits (hn : 64 ≤ n) : (bits n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have lg := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have one : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have le : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have log := Real.log_le_log (by positivity) le
  rw [Real.log_pow] at log
  have lb := Real.log_le_log (by norm_num) one
  unfold bits
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith)
    (show (0 : ℝ) ≤ Nat.log 2 n by positivity)]

theorem root_ineq {x y z : ℝ} {d : ℕ} (hd : d ≠ 0) (hx : 0 ≤ x)
    (hy : 0 < y) (hz : 0 ≤ z) (le : z ≤ root d x y) : z^d*y ≤ x := by
  apply (le_div_iff₀ hy).mp
  have h := pow_le_pow_left₀ hz le d
  rwa [root,Real.rpow_inv_natCast_pow (div_nonneg hx hy.le) hd] at h

theorem slack_pos (hh : H ≠ 0) : (1 : ℝ) ≤ slack H := by
  exact_mod_cast (show 1 ≤ slack H by unfold slack; nlinarith [Nat.pos_of_ne_zero hh])

theorem constant_pos (hh : H ≠ 0) : 0 < constant H := by
  unfold constant
  have := slack_pos hh
  positivity

theorem cutoff_scale (hn : 64 ≤ n) (hm : n ≤ m) (hh : H ≠ 0) :
    Scale n m (cutoff (constant H) n m) H := by
  let D := cutoff (constant H) n m
  let S : ℝ := slack H
  have sp : 1 ≤ S := slack_pos hh
  have mp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have np : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have lp := Real.log_pos np
  have sum : (m : ℝ) + n ≤ 2*m := by
    have le : (n : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h : 4*S*D ≤ magnitude n m := by
    apply (le_inv_mul_iff₀ (by positivity : 0 < 4*S)).mp
    have mag : 0 ≤ magnitude n m := le_max_of_le_left (by unfold root; positivity)
    exact Nat.floor_le (mul_nonneg (constant_pos hh).le mag)
  change Scale n m D H
  unfold magnitude at h
  rcases le_max_iff.mp h with first | rest
  · left
    have bound := root_ineq (by decide : 4 ≠ 0) (by positivity) mp (by positivity) first
    have realBound : ((m : ℝ)+n) * (S*D^2)^2 ≤ (n:ℝ)^2 := by
      calc
        _ ≤ 2*m * (S*D^2)^2 := by gcongr
        _ = 2 * S^2 * ((D:ℝ)^4 * m) := by ring
        _ ≤ 4^4 * S^4 * ((D:ℝ)^4 * m) := by gcongr <;> norm_num
        _ = (4*S*D)^4 * m := by ring
        _ ≤ _ := bound
    unfold S at realBound
    exact_mod_cast realBound
  rcases le_max_iff.mp rest with second | third
  · right; left
    have bound := root_ineq (by decide : 9 ≠ 0) (by positivity) mp (by positivity) second
    have realBound : ((m : ℝ)+n) * (S*D^3)^3 ≤ (n:ℝ)^3 := by
      calc
        _ ≤ 2*m * (S*D^3)^3 := by gcongr
        _ = 2 * S^3 * ((D:ℝ)^9 * m) := by ring
        _ ≤ 4^9 * S^9 * ((D:ℝ)^9 * m) := by gcongr <;> norm_num
        _ = (4*S*D)^9 * m := by ring
        _ ≤ _ := bound
    unfold S at realBound
    exact_mod_cast realBound
  · right; right
    have bound := root_ineq (by decide : 7 ≠ 0) (by positivity) (by positivity) (by positivity) third
    have realBound : ((m : ℝ)+n) * S^3 * D^7 * (bits n : ℝ)^2 ≤ (n:ℝ)^3 := by
      calc
        _ ≤ 2*m * S^3 * D^7 * (4*Real.log n)^2 := by gcongr; exact log_bits hn
        _ = 32 * S^3 * ((D:ℝ)^7 * (m * (Real.log n)^2)) := by ring
        _ ≤ 4^7 * S^7 * ((D:ℝ)^7 * (m * (Real.log n)^2)) := by gcongr <;> norm_num
        _ = (4*S*D)^7 * (m * (Real.log n)^2) := by ring
        _ ≤ _ := bound
    unfold S at realBound
    exact_mod_cast realBound

end
end TernaryLWE
