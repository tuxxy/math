module

public import SemaevStacksProjectivePointSections
public import SemaevStacksProjectivePowerPoint
public import SemaevStacksFoldRationalSection

/-! The degree in the projective chart is normalized before comparing sections. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open SemaevGeometry.StacksP1

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K]

set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous section is unchanged by rewriting its grading index. -/
theorem foldSection_degree_transport {n i j : ℕ} (h : i = j)
    (f : Fin n → MvPolynomial (Fin 2) K)
    (hi : ∀ a, f a ∈ pointLineGrading K i) (hj : ∀ a, f a ∈ pointLineGrading K j) :
    (eqToHom (congrArg (fun d : ℕ => foldBox (pointProjectiveLine K)
        (fun _ : Fin n => twistingSheaf (pointLineGrading K) (d : ℤ))) h)).app ⊤
      (foldSection (pointProjectiveLine K) (fun _ : Fin n => twistingSheaf (pointLineGrading K) (i : ℤ))
        (fun a => degreeSection (pointLineGrading K) i ⟨f a, hi a⟩)) =
    foldSection (pointProjectiveLine K) (fun _ : Fin n => twistingSheaf (pointLineGrading K) (j : ℤ))
      (fun a => degreeSection (pointLineGrading K) j ⟨f a, hj a⟩) := by
  subst j
  simp

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.foldSection_degree_transport
