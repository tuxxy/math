module

public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.SerreSheafMultiplication
public import Mathlib.Algebra.Polynomial.Homogenize

/-! Multiplication on the coefficient sheaves on the projective line. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Polynomial
open Stacks.ProjectiveCohomology Stacks.ProjectiveSpace.Cohomology
open Stacks.AlgebraicGeometry.ProjTwistedSections (twistScalarSheafMap twistScalarSheafMap_add homogeneousMul_mem_twistGrading)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SemaevGeometry.StacksP1

variable {R : Type u} [CommRing R]

/-- The degree-`d` homogenization induces a morphism of coefficient sheaves on `ℙ¹`. -/
def twistMultiply (a e : ℤ) (d : ℕ) (h : a + (d : ℤ) = e) (F : R[X]) :
    ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R 1) a ⟶
      ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R 1) e :=
  twistScalarSheafMap (polyGrading R 1) d a e (by omega)
    ⟨F.homogenize d, (MvPolynomial.mem_homogeneousSubmodule d _).2
      (Polynomial.isHomogeneous_homogenize F)⟩

/-- Adding affine polynomials adds the induced sheaf morphisms. -/
theorem twistMultiply_add (a e : ℤ) (d : ℕ) (h : a + (d : ℤ) = e) (F G : R[X]) :
    twistMultiply a e d h (F+G) = twistMultiply a e d h F + twistMultiply a e d h G := by
  let f : polyGrading R 1 d := ⟨F.homogenize d, Polynomial.isHomogeneous_homogenize F⟩
  let g : polyGrading R 1 d := ⟨G.homogenize d, Polynomial.isHomogeneous_homogenize G⟩
  have hfg : (⟨(F+G).homogenize d, Polynomial.isHomogeneous_homogenize (F+G)⟩ :
      polyGrading R 1 d) = f+g := Subtype.ext (Polynomial.homogenize_add F G d)
  unfold twistMultiply
  rw [hfg]
  exact twistScalarSheafMap_add (polyGrading R 1) d a e (by omega) f g

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On every standard chart the sheaf map multiplies the local fraction by the
prescribed homogenization. -/
theorem twistMultiply_chart_fraction (a e : ℤ) (d : ℕ) (h : a + (d : ℤ) = e)
    (F : R[X]) (s : Finset (Fin 2)) (hs : s.Nonempty) (x : chartSheafSections R 1 a s) :
    ((chartSectionsAddEquiv R 1 e s hs
      (((twistMultiply a e d h F).val.app
        (op (ProjectiveSpectrum.basicOpen (polyGrading R 1) (chartDenom R 1 s)))).hom x) :
      twistSections R 1 e s) : LocalizedModule.Away (chartDenom R 1 s) (MvPolynomial (Fin 2) R)) =
      F.homogenize d • ((chartSectionsAddEquiv R 1 a s hs x : twistSections R 1 a s) :
        LocalizedModule.Away (chartDenom R 1 s) (MvPolynomial (Fin 2) R)) := by
  exact coe_chartSectionsAddEquiv_associatedModuleSheafMap R 1 (F.homogenize d)
    (homogeneousMul_mem_twistGrading (polyGrading R 1) d a e (by omega)
      ⟨F.homogenize d, Polynomial.isHomogeneous_homogenize F⟩) s hs x

end SemaevGeometry.StacksP1

#print axioms SemaevGeometry.StacksP1.twistMultiply_add
#print axioms SemaevGeometry.StacksP1.twistMultiply_chart_fraction
