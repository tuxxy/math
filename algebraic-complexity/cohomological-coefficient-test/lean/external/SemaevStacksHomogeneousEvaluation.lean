module

public import SemaevMultihomogenization
public import Mathlib.Algebra.Polynomial.Homogenize

@[expose] public noncomputable section

namespace SemaevGeometry.StacksProduct

open MvPolynomial SemaevLastFall

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-- The coefficient of a monomial is incorporated in a single factor. -/
def weightedAxisPolynomial (axis : Fin n) (c : K) (e : Fin n → ℕ)
    (i : Fin n) : Polynomial K :=
  if i = axis then c • Polynomial.X ^ e i else Polynomial.X ^ e i

theorem weightedAxisPolynomial_eq_update (axis : Fin n) (c : K) (e : Fin n → ℕ) :
    weightedAxisPolynomial axis c e = Function.update (fun i => (Polynomial.X : Polynomial K) ^ e i)
      axis (c • Polynomial.X ^ e axis) := by
  funext i
  by_cases hi : i = axis
  · subst i
    simp [weightedAxisPolynomial]
  · simp [weightedAxisPolynomial, hi]

theorem weightedAxisPolynomial_homogenize_eval (axis : Fin n)
    (c : K) (e : Fin n → ℕ) (d : ℕ) (z : Fin n → K × K)
    (i : Fin n) (hi : e i ≤ d) :
    eval ![(z i).1, (z i).2] ((weightedAxisPolynomial axis c e i).homogenize d) =
      (if i = axis then c else 1) * ((z i).1 ^ e i * (z i).2 ^ (d - e i)) := by
  by_cases heq : i = axis
  · rw [weightedAxisPolynomial, ite_eq_left heq, ite_eq_left heq, ← Polynomial.C_mul',
      Polynomial.homogenize_C_mul, Polynomial.homogenize_X_pow hi]
    simp
  · rw [weightedAxisPolynomial, ite_eq_right heq, ite_eq_right heq, Polynomial.homogenize_X_pow hi]
    simp

theorem prod_weightedAxisPolynomial_eq_homogeneousWeight (axis : Fin n)
    (c : K) (e : Fin n → ℕ) (d : ℕ) (z : Fin n → K × K) (he : ∀ i, e i ≤ d) :
    (∏ i, eval ![(z i).1, (z i).2] ((weightedAxisPolynomial axis c e i).homogenize d)) =
      c * (∏ i, (z i).1 ^ e i * (z i).2 ^ (d - e i)) := by
  calc
    _ = ∏ i, (if i = axis then c else 1) * ((z i).1 ^ e i * (z i).2 ^ (d - e i)) := by
      apply Finset.prod_congr rfl
      intro i _
      exact weightedAxisPolynomial_homogenize_eval axis c e d z i (he i)
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

theorem sum_prod_weightedAxisPolynomial_eq_eval_multihomogenize (axis : Fin n)
    (p : MvPolynomial (Fin n) K) (d : ℕ) (z : Fin n → K × K)
    (hp : ∀ i, p.degreeOf i ≤ d) :
    (∑ e ∈ p.support, ∏ i, eval ![(z i).1, (z i).2]
      ((weightedAxisPolynomial axis (p.coeff e) e i).homogenize d)) =
      eval (Sum.elim (fun i => (z i).1) (fun i => (z i).2)) (multihomogenize d p) := by
  rw [eval_multihomogenize, homogeneousEval_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact prod_weightedAxisPolynomial_eq_homogeneousWeight axis (p.coeff e) e d z
    (fun i => (le_degreeOf_of_mem_support i he).trans (hp i))

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.prod_weightedAxisPolynomial_eq_homogeneousWeight
#print axioms SemaevGeometry.StacksProduct.sum_prod_weightedAxisPolynomial_eq_eval_multihomogenize
#print axioms SemaevGeometry.StacksProduct.weightedAxisPolynomial_eq_update
