module

public import StacksFrontier.RingTheory.GradedAlgebra.SymmetricAway.DegreeOneChart
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! Evaluation of homogeneous fractions at a normalized projective point. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksP1

open MvPolynomial Stacks.SymmetricAway

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [CommRing K] {σ : Type v}

/-- The chart homomorphism at coordinates whose `i`-th entry is one. -/
def pointChartEval (i : σ) (x : σ → K) : chartRing K i →+* K :=
  (eval fun j : {j : σ // j ≠ i} => x j).comp (chartSpecialize i)

/-- The fraction `f/X_i^d` specializes to `f(x)` when `x_i = 1`. -/
theorem pointChartEval_mkChart (i : σ) (x : σ → K) (one : x i = 1) (d : ℕ)
    (f : MvPolynomial σ K) (hf : f ∈ homogeneousSubmodule σ K d) :
    pointChartEval i x (mkChart i d f hf) = eval x f := by
  rw [pointChartEval, RingHom.comp_apply, chartSpecialize_mkChart]
  have h : (eval fun j : {j : σ // j ≠ i} => x j).comp (dehomogenize i).toRingHom = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (eval fun j : {j : σ // j ≠ i} => x j) (dehomogenize i (C r)) = eval x (C r)
      rw [dehomogenize_C, eval_C, eval_C]
    · intro j
      by_cases eq : j = i
      · subst j
        simp [one]
      · simp [dehomogenize_X_of_ne eq]
  exact RingHom.congr_fun h f

/-- This chart map agrees with ordinary polynomial evaluation when there is one
remaining coordinate. -/
theorem pointChartEval_eq_evalRingHom (i : σ) [Unique {j : σ // j ≠ i}]
    (x : σ → K) (t : K) (value : ∀ j : {j : σ // j ≠ i}, x j = t) :
    pointChartEval i x = (Polynomial.evalRingHom t).comp
      ((chartAlgEquiv (R := K) i).symm.trans (uniqueAlgEquiv K {j : σ // j ≠ i})).toRingHom := by
  let e := chartAlgEquiv (R := K) i
  let p := uniqueAlgEquiv K {j : σ // j ≠ i}
  have h : (eval fun j : {j : σ // j ≠ i} => x j) = (Polynomial.evalRingHom t).comp p.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change eval _ (C r) = (Polynomial.evalRingHom t) (p (C r))
      rw [eval_C, show p (C r) = Polynomial.C r from p.commutes r]
      exact (Polynomial.eval_C (x := t)).symm
    · intro j
      change eval _ (X j) = (Polynomial.evalRingHom t) (p (X j))
      rw [eval_X, value]
      have hX : p (X j) = Polynomial.X := by simp [p]
      rw [hX]
      exact (Polynomial.eval_X (x := t)).symm
  apply RingHom.ext
  intro a
  obtain ⟨z, rfl⟩ := e.surjective a
  change pointChartEval i x (e z) = (Polynomial.evalRingHom t) ((e.symm.trans p) (e z))
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  unfold pointChartEval
  change (eval fun j : {j : σ // j ≠ i} => x j) (chartSpecialize i (toChart i z)) = _
  rw [chartSpecialize_toChart]
  exact RingHom.congr_fun h z

end SemaevGeometry.StacksP1

#print axioms SemaevGeometry.StacksP1.pointChartEval_mkChart
#print axioms SemaevGeometry.StacksP1.pointChartEval_eq_evalRingHom
