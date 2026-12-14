module

public import SemaevStacksP1
public import StacksFrontier.AlgebraicGeometry.TwistRigidity.Pointwise
public import StacksFrontier.AlgebraicGeometry.QuasiAffineNonvanishing.Basic

/-! The global section attached to a homogenized polynomial. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Polynomial TopologicalSpace
open Stacks.ProjectiveCohomology
open Stacks.AlgebraicGeometry.TwistRigidity
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SemaevGeometry.StacksP1

variable {R : Type u} [CommRing R]

/-- The restriction of the degree-d homogenization to an open of the projective line. -/
@[expose] def homogenizedSectionOn (d : ℕ) (p : R[X]) (V : (AlgebraicGeometry.Proj (polyGrading R 1)).Opens) :
    (twistingSheaf (polyGrading R 1) (d : ℤ)).val.obj (op V) :=
  degreeSectionOn (polyGrading R 1) d (Polynomial.isHomogeneous_homogenize p) V

set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous section, with all its compatible open restrictions. -/
@[expose] def homogenizedSections (d : ℕ) (p : R[X]) :
    (twistingSheaf (polyGrading R 1) (d : ℤ)).sections :=
  Stacks.SheafOfModules.sectionsOfTopOfRingSheaf (twistingSheaf (polyGrading R 1) (d : ℤ))
    (degreeSection (polyGrading R 1) d ⟨p.homogenize d, Polynomial.isHomogeneous_homogenize p⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the homogeneous section over an open restricts its global value. -/
theorem homogenizedSections_eval (d : ℕ) (p : R[X]) (U : (AlgebraicGeometry.Proj (polyGrading R 1)).Opens) :
    (homogenizedSections d p).eval (op U) = homogenizedSectionOn d p U := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The compatible homogeneous section restricts to the standard global section at the top. -/
theorem homogenizedSections_eval_top (d : ℕ) (p : R[X]) :
    (homogenizedSections d p).eval (op ⊤) =
      degreeSection (polyGrading R 1) d ⟨p.homogenize d, Polynomial.isHomogeneous_homogenize p⟩ :=
  Stacks.SheafOfModules.sectionsOfTopOfRingSheaf_eval_top
    (twistingSheaf (polyGrading R 1) (d : ℤ))
    (degreeSection (polyGrading R 1) d ⟨p.homogenize d, Polynomial.isHomogeneous_homogenize p⟩)

end SemaevGeometry.StacksP1

#print axioms SemaevGeometry.StacksP1.homogenizedSections_eval_top
