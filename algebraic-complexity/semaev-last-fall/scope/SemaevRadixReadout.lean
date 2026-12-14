import Mathlib.Data.Nat.Digits.Lemmas
import SemaevGridReadout

/-! Radix truncation selects one cell, and reweighting its top readout returns its value. -/

open scoped BigOperators

namespace SemaevRadixReadout

theorem existsUnique_radix_digits {d r q u : ℕ} (hd : 1 < d) (hq : q ≤ d ^ r) (hu : u < q) :
    ∃! digits : List ℕ, digits.length = r ∧ (∀ a ∈ digits, a < d) ∧
      Nat.ofDigits d digits < q ∧ Nat.ofDigits d digits % q = u := by
  let base := Nat.digits d u
  let digits := base ++ List.replicate (r - base.length) 0
  have hbase : base.length ≤ r := (Nat.digits_length_le_iff hd u).mpr (hu.trans_le hq)
  have hlength : digits.length = r := by
    simp only [digits, List.length_append, List.length_replicate]
    omega
  have hsmall : ∀ a ∈ digits, a < d := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact Nat.digits_lt_base (by omega) ha
    · have hzero := List.eq_of_mem_replicate ha
      omega
  have hvalue : Nat.ofDigits d digits = u := by
    simpa [digits, base, Nat.ofDigits_append_replicate_zero] using Nat.ofDigits_digits d u
  refine ⟨digits, ⟨hlength, hsmall, hvalue ▸ hu, ?_⟩, ?_⟩
  · rw [hvalue, Nat.mod_eq_of_lt hu]
  · rintro other ⟨hlen, hdigits, hlt, hmod⟩
    apply Nat.ofDigits_inj_of_len_eq hd (hlen.trans hlength.symm) hdigits hsmall
    rw [hvalue, ← hmod, Nat.mod_eq_of_lt hlt]

theorem singleton_coefficient_readout {F σ : Type*} [Field F] [DecidableEq F]
    [Fintype σ] [DecidableEq σ] (nodes : σ → Finset F)
    (x : ∀ i, ↥(nodes i)) (value : F) :
    SemaevLastFall.tensorGridReadout nodes (fun y =>
      if y = x then value / (∏ i, SemaevLastFall.topLagrangeWeight (nodes i) (x i)) else 0) =
      value := by
  classical
  have hweight : (∏ i, SemaevLastFall.topLagrangeWeight (nodes i) (x i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [SemaevLastFall.topLagrangeWeight,
      ← Lagrange.natDegree_basis Function.injective_id.injOn (x i).property,
      ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr
      (Lagrange.basis_ne_zero Function.injective_id.injOn (x i).property)
  rw [SemaevLastFall.tensorGridReadout, Finset.sum_eq_single x]
  · simp [hweight, mul_div_cancel₀]
  · intro y _ hne
    simp [hne]
  · simp

end SemaevRadixReadout
