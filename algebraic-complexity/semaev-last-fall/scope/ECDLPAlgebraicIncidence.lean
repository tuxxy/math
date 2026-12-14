import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! Finite incidence bookkeeping for algebraic approximations to an elliptic logarithm. -/

open scoped BigOperators

namespace ECDLPAlgebraicIncidence

open Finset

theorem ordered_pairs_le_with_exceptions {G : Type*} [AddCommGroup G] [DecidableEq G]
    (points differences exceptional : Finset G) (bound : ℕ)
    (hmap : ∀ a ∈ points, ∀ b ∈ points, a ≠ b → a - b ∈ differences)
    (hgood : ∀ d ∈ differences, d ∉ exceptional →
      (points.offDiag.filter fun ab => ab.1 - ab.2 = d).card ≤ bound) :
    points.card * (points.card - 1) ≤ differences.card * bound +
      exceptional.card * points.card := by
  have maps : (points.offDiag : Set (G × G)).MapsTo (fun ab => ab.1 - ab.2) differences := by
    intro ab h
    obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp h
    exact hmap ab.1 ha ab.2 hb hne
  have fibre_le (d : G) : (points.offDiag.filter fun ab => ab.1 - ab.2 = d).card ≤ points.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro ab hab
      exact (mem_offDiag.mp (mem_filter.mp hab).1).1
    · intro ab hab cd hcd hfst
      have hgap := (mem_filter.mp hab).2.trans (mem_filter.mp hcd).2.symm
      have heq : ab.1 - ab.2 = ab.1 - cd.2 := by simpa only [hfst] using hgap
      have hsnd := congrArg (fun x => ab.1 - x) heq
      exact Prod.ext hfst (by simpa only [sub_sub_cancel] using hsnd)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← offDiag_card]
  calc
    points.offDiag.card =
        ∑ d ∈ differences, (points.offDiag.filter fun ab => ab.1 - ab.2 = d).card :=
      card_eq_sum_card_fiberwise maps
    _ ≤ ∑ d ∈ differences, (bound + if d ∈ exceptional then points.card else 0) := by
      refine sum_le_sum fun d hd => ?_
      by_cases he : d ∈ exceptional
      · simpa only [ite_eq_left he] using (fibre_le d).trans (Nat.le_add_left _ _)
      · simpa only [ite_eq_right he, Nat.add_zero] using hgood d hd he
    _ = differences.card * bound + (differences.filter fun d => d ∈ exceptional).card * points.card := by
      rw [sum_add_distrib, sum_const_nat fun _ _ => rfl, ← sum_filter,
        sum_const_nat fun _ _ => rfl]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card fun _ h => (mem_filter.mp h).2)) _

theorem component_points_le {n x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e)
    (hpairs : n * (n - 1) ≤ e * n + 4 * x) :
    n ≤ e + 1 + 2 * Real.sqrt x := by
  have hroot := Real.sq_sqrt hx
  have hnonneg := Real.sqrt_nonneg x
  by_contra! h
  have hprod : 0 < (n - (e + 1) - 2 * Real.sqrt x) * (n - (e + 1) + 2 * Real.sqrt x) :=
    mul_pos (by linarith) (by linarith)
  have hcross : 0 ≤ (e + 1) * (n - (e + 1)) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [hroot, hprod, hcross, hpairs]

theorem sum_component_points_le {ι : Type*} (components : Finset ι) (n a b : ι → ℝ)
    (q e : ℝ) (hq : 0 ≤ q) (he : 0 ≤ e) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hpairs : ∀ i ∈ components, n i * (n i - 1) ≤ e * n i + 4 * (q * a i * b i)) :
    ∑ i ∈ components, n i ≤ (e + 1) * components.card +
      2 * Real.sqrt q * Real.sqrt (∑ i ∈ components, a i) * Real.sqrt (∑ i ∈ components, b i) := by
  have hcauchy := Real.sum_sqrt_mul_sqrt_le components ha hb
  calc
    ∑ i ∈ components, n i ≤ ∑ i ∈ components, (e + 1 + 2 * Real.sqrt (q * a i * b i)) :=
      sum_le_sum fun i hi => component_points_le (mul_nonneg (mul_nonneg hq (ha i)) (hb i))
        he (hpairs i hi)
    _ = (e + 1) * components.card +
        (2 * Real.sqrt q) * ∑ i ∈ components, Real.sqrt (a i) * Real.sqrt (b i) := by
      rw [sum_add_distrib, Finset.mul_sum]
      congr 1
      · simp only [sum_const, nsmul_eq_mul]
        ring
      · refine sum_congr rfl fun i _ => ?_
        rw [Real.sqrt_mul (mul_nonneg hq (ha i)), Real.sqrt_mul hq]
        ring
    _ ≤ _ := by
      rw [mul_assoc (2 * Real.sqrt q)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcauchy (by positivity))

end ECDLPAlgebraicIncidence
