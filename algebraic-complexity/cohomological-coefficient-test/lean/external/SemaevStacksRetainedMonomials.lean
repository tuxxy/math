module

public import SemaevMultihomogenization

/-! The selected monomials and coordinate labels of a retained leading face. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open Polynomial SemaevLastFall
open scoped Classical

universe u

variable {K σ : Type u} [Field K]
variable {selected tested : Finset σ} {n : ℕ}

/-- Order the retained tested and exterior axes by a chosen label equivalence. -/
@[expose] def retainedCoordinateOrder (included : tested ⊆ selected)
    (axes : Fin n ≃ SliceExterior (selected \ tested)) :
    SliceAngular tested ⊕ SliceExterior selected ≃ Fin n :=
  (retainedAxisEquiv included).trans axes.symm

/-- One factor polynomial for each monomial of the frozen face. -/
@[expose] def retainedMonomialFactors (axes : Fin n ≃ SliceExterior (selected \ tested))
    (v : σ →₀ ℕ) (i : Fin n) : K[X] :=
  X ^ v (axes i).val

/-- Evaluation of the attached coefficient list is evaluation of the homogenized face. -/
theorem sum_attached_homogeneousWeight_eq_frozenLeadingFace [Fintype σ]
    (p : MvPolynomial σ K) (selected tested : Finset σ) (d : ℕ)
    (axes : Fin n ≃ SliceExterior (selected \ tested)) (z : Fin n → K × K) :
    (∑ v ∈ (p.support.filter (onFrozenSourceFace selected tested d)).attach,
      p.coeff v.val * ∏ i, (z i).1 ^ v.val (axes i).val * (z i).2 ^ (d - v.val (axes i).val)) =
      homogeneousEval d z (MvPolynomial.rename axes.symm (frozenLeadingFace p (selected \ tested) d)) := by
  rw [homogeneousEval_frozenLeadingFace_reindex p selected tested d n axes z]
  exact Finset.sum_attach (p.support.filter (onFrozenSourceFace selected tested d))
    (fun v => p.coeff v * ∏ i, (z i).1 ^ v (axes i).val * (z i).2 ^ (d - v (axes i).val))

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.sum_attached_homogeneousWeight_eq_frozenLeadingFace
