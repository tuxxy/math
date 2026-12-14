import SemaevCapped
import LWEImports

/-!
# Algebraic steps for random-right-hand-side ternary LWE

A common polynomial factor lifts an entire capped derivation. The second
difference reads the leading coefficient of a reduced univariate polynomial.
-/

namespace TernaryLWERHSReductions

open MvPolynomial SemaevLastFall

theorem guarded_capped_lift
    {F σ τ : Type*} [Field F]
    {source : Set (MvPolynomial σ F)} {target : Set (MvPolynomial τ F)}
    {cap overhead : ℕ}
    (extend : MvPolynomial σ F →ₐ[F] MvPolynomial τ F)
    (guard : MvPolynomial τ F)
    (degree_extend : ∀ p, (extend p).totalDegree ≤ p.totalDegree)
    (degree_guard : guard.totalDegree ≤ overhead)
    (seeds : ∀ p ∈ source, p.totalDegree ≤ cap →
      guard * extend p ∈ cappedSpace target (cap + overhead))
    {p : MvPolynomial σ F} (hp : p ∈ cappedSpace source cap) :
    guard * extend p ∈ cappedSpace target (cap + overhead) := by
  let lift := (LinearMap.mulLeft F guard).comp extend.toLinearMap
  have transfer : cappedSpace source cap ≤
      (cappedSpace target (cap + overhead)).comap lift := by
    apply cappedSpace_le
    · exact seeds
    · intro u g hg hcap
      change guard * extend g ∈ cappedSpace target (cap + overhead) at hg
      change guard * extend (u * g) ∈ cappedSpace target (cap + overhead)
      have hdegree : (guard * extend (u * g)).totalDegree ≤ cap + overhead := by
        have hprod := totalDegree_mul guard (extend (u * g))
        have hext := degree_extend (u * g)
        omega
      rw [map_mul, mul_left_comm guard] at hdegree ⊢
      exact mul_mem_cappedSpace hg hdegree
  exact transfer hp

theorem positive_branch_identity {R : Type*} [CommRing R] (a b w : R) :
    (w ^ 2 + w) * (((a + b * w) ^ 3 - (a + b * w)) - ((a + b) ^ 3 - (a + b))) =
      (w ^ 3 - w) * (b * ((a + b * w) ^ 2 + (a + b * w) * (a + b) + (a + b) ^ 2 - 1)) := by
  ring

theorem branch_difference {R : Type*} [CommRing R] (w : R) :
    (w ^ 2 + w) - ((-w) ^ 2 + (-w)) = 2 * w := by
  ring

open Polynomial

theorem coeff_second_difference {F : Type*} [Field F] (p : Polynomial F)
    (k : ℕ) (hdegree : p.natDegree = k + 2) :
    (taylor (1 : F) p - Polynomial.C 2 * p + taylor (-1 : F) p).coeff k =
      2 * ((k + 2).choose k : F) * p.leadingCoeff := by
  have hsmall : (hasseDeriv k p).natDegree < 3 := by
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hconstant : (hasseDeriv k p).coeff 0 = p.coeff k := by
    simp [hasseDeriv_coeff]
  calc
    _ = 2 * (hasseDeriv k p).coeff 2 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, taylor_coeff,
        Polynomial.coeff_C_mul]
      rw [← hconstant, eval_eq_sum_range' hsmall (1 : F), eval_eq_sum_range' hsmall (-1 : F)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    _ = _ := by
      rw [hasseDeriv_coeff, (show 2 + k = k + 2 by omega), ← hdegree, coeff_natDegree]
      ring

end TernaryLWERHSReductions
