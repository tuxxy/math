module

public import SemaevStacksSignedCoordinateOrder
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwist
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison

/-! The coefficient bundles on the projective line in signed-fibre order. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksFibreVanishing

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev coefficientLineGrading (K : Type u) [Field K] := MvPolynomial.homogeneousSubmodule (Fin 2) K

/-- The projective line with the structure map of the Serre coefficient test. -/
abbrev coefficientProjectiveLine (K : Type u) [Field K] : Over (Spec (.of K)) :=
  Over.mk (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K 1)

/-- The coefficient bundles on individual signed projective coordinates. -/
abbrev signedProjectiveTwist (K : Type u) [Field K] (k m : ℕ) (A B : ℤ)
    (i : Fin (k+m+1)) : (coefficientProjectiveLine K).left.Modules :=
  twistingSheaf (coefficientLineGrading K) (signedProjectiveDegree k m A B i)

end SemaevGeometry.StacksFibreVanishing
