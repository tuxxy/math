module

public import SemaevStacksP1CohomologyAction

/-! Adjoint bounded affine multiplication in degree-one projective-line cohomology. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open Stacks.ProjectiveCohomology Stacks.ProjectiveSpace.Cohomology

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SemaevGeometry.StacksP1

variable {R : Type u} [CommRing R]

private theorem evaluate_dual_action {P Q : Type u}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (l : Module.Dual R P) (m : Module.Dual R Q) (f : P →ₗ[R] Q)
    (v : P) (w : Q) (left right : R)
    (hl : left = l v) (hm : l = f.dualMap m) (hv : f v = w) (hr : right = m w) :
    left = right := by
  rw [hl, hm, LinearMap.dualMap_apply, hv, hr]

set_option maxRecDepth 2500 in
set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- In degree one, cohomology sees the adjoint of bounded multiplication on a tested axis. -/
theorem h1BoundedDual_cohomologyMultiply (a d : ℕ) (F : R[X]) (hF : F.natDegree ≤ d)
    (x : twistCohomology R 1 (topTwist (a+d)) 1) (p : Polynomial.degreeLT R (a+1)) :
    h1BoundedDual (R := R) a ((cohomologyMultiply (R := R) 1 (topTwist (a+d)) (topTwist a) d
      (topTwist_add a d) F).hom x) p =
      h1BoundedDual (R := R) (a+d) x (boundedMultiply (R := R) a d F hF p) := by
  let h := topTwist_add a d
  let z : twistCohomology R 1 (topTwist a) 1 :=
    (cohomologyMultiply (R := R) 1 (topTwist (a+d)) (topTwist a) d h F).hom x
  let P := ↥(twistChart R 1 (-topTwist a - ((1 : ℤ)+1)) (∅ : Set (Fin 2)))
  let Q := ↥(twistChart R 1 (-topTwist (a+d) - ((1 : ℤ)+1)) (∅ : Set (Fin 2)))
  let l : Module.Dual R Q := (serreTwistCohomology R 0 (topTwist (a+d))).degreeTop.hom.hom x
  let m : Module.Dual R P := (serreTwistCohomology R 0 (topTwist a)).degreeTop.hom.hom z
  let v : P := dualPolynomialChart (R := R) a p.val
  let q := boundedMultiply (R := R) a d F hF p
  let action : P →ₗ[R] Q := chartMul (polynomialChart (R := R) d F)
    (dualDegree_add_of_add 0 h) (∅ : Set (Fin 2))
  have action_dual : m = action.dualMap l := cohomologyMultiply_dualChart (R := R) a d F x
  have chart : action v = dualPolynomialChart (R := R) (a+d) q.val :=
    chartMul_dualPolynomialChart (R := R) a d F p.val hF (natDegree_le_bounded p)
  exact evaluate_dual_action m l action v (dualPolynomialChart (R := R) (a+d) q.val) _ _
    (h1BoundedDual_apply_dualPolynomialChart (R := R) a z p) action_dual chart
    (h1BoundedDual_apply_dualPolynomialChart (R := R) (a+d) x q)

end SemaevGeometry.StacksP1

#print axioms SemaevGeometry.StacksP1.h1BoundedDual_cohomologyMultiply
