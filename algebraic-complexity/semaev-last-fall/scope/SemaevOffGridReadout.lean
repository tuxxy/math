import SemaevGridReadout

/-! The top grid coefficient readout computes canonical evaluations after reweighting. -/

open scoped BigOperators

namespace SemaevLastFall

variable {F σ : Type*} [Field F] [DecidableEq F] [Fintype σ]

theorem topLagrangeWeight_mul_nodal_div (nodes : Finset F) (b : ↥nodes)
    (z : F) (hz : z ∉ nodes) :
    topLagrangeWeight nodes b * ((Lagrange.nodal nodes id).eval z / (z - b)) =
      (Lagrange.basis nodes id b).eval z := by
  have hzb : z ≠ id (b : F) := fun h => hz (h.symm ▸ b.property)
  rw [Lagrange.eval_basis_not_at_node b.property hzb, topLagrangeWeight,
    ← Lagrange.natDegree_basis Function.injective_id.injOn b.property,
    ← Polynomial.leadingCoeff, Lagrange.leadingCoeff_basis Function.injective_id.injOn b.property,
    Lagrange.nodalWeight, Finset.prod_inv_distrib]
  simp only [id_eq, div_eq_mul_inv]
  ring

theorem tensorGridReadout_offGrid [DecidableEq σ] (nodes : σ → Finset F) (a : σ → F)
    (ha : ∀ i, a i ∉ nodes i) (f : (∀ i, ↥(nodes i)) → F) :
    tensorGridReadout nodes (fun x =>
      (∏ i, (Lagrange.nodal (nodes i) id).eval (a i) / (a i - x i)) * f x) =
      ∑ x : ∀ i, ↥(nodes i), (∏ i, (Lagrange.basis (nodes i) id (x i)).eval (a i)) * f x := by
  unfold tensorGridReadout
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg (· * f x) (Finset.prod_congr rfl fun i _ =>
    topLagrangeWeight_mul_nodal_div (nodes i) (x i) (a i) (ha i))

/-- Reweighting the top coefficient functional evaluates the canonical shared-grid normal form. -/
theorem tensorGridReadout_eq_eval_gridNormal [DecidableEq σ] (grid : Finset F)
    (a : σ → F) (ha : ∀ i, a i ∉ grid) (f : MvPolynomial σ F) :
    tensorGridReadout (fun _ : σ => grid) (fun x =>
      (∏ i, (Lagrange.nodal grid id).eval (a i) / (a i - x i)) *
      MvPolynomial.eval (fun i => (x i : F)) f) =
      MvPolynomial.eval a (gridNormal grid f) := by
  rw [tensorGridReadout_offGrid _ a ha]
  unfold gridNormal gridInterpolant
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr (by ext; simp) fun x _ => ?_
  rw [mul_comm]
  exact congrArg (MvPolynomial.eval (fun i => (x i : F)) f * ·)
    (Finset.prod_congr rfl fun i _ => by
      simp [axisInterpolant, Lagrange.basis, Lagrange.basisDivisor, map_prod,
        Polynomial.eval_prod])

end SemaevLastFall
