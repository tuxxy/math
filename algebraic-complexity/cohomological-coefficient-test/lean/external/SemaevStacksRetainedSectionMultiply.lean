module

public import SemaevStacksMixedMultiplication
public import SemaevStacksRetainedMonomials

/-! The shared sheaf map used by the retained-section and coefficient proofs. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory SemaevLastFall
open scoped Classical

universe u

variable {K σ : Type u} [Field K] [Fintype σ]
variable {selected tested : Finset σ} {n : ℕ}

/-- The multiplication map of the frozen-face monomial expansion. -/
@[expose] def retainedSectionMultiply (p : MvPolynomial σ K) (included : tested ⊆ selected)
    (axes : Fin n ≃ SliceExterior (selected \ tested)) (a b d : ℕ)
    (i : SliceExterior selected) :
    let e := retainedCoordinateOrder included axes
    foldBox (coefficientLine K) (mixedFactors K e (a+d) b) ⟶
      foldBox (coefficientLine K) (mixedFactors K e a (b+d)) :=
  mixedSectionMultiply (retainedCoordinateOrder included axes) a b d i
    (p.support.filter (onFrozenSourceFace selected tested d)).attach
    (fun v => p.coeff v.val) (fun v => retainedMonomialFactors axes v.val)

end SemaevGeometry.StacksProduct
