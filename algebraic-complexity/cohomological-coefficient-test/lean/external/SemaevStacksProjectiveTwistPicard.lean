module

public import StacksFrontier.AlgebraicGeometry.PicardGroup.Scheme
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.Basic
public import StacksFrontier.AlgebraicGeometry.ProjTwistDegreeOneCover.Basic

/-! The Picard classes of the twists on polynomial projective space. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksProjectiveTwist

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.SheafOfModules

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒢" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "𝒫" => AlgebraicGeometry.Proj 𝒢
local notation "twist" => twistingSheaf 𝒢

/-- The degree-one grading trivializes each projective-space twist locally. -/
theorem isInvertible_twistingSheaf (m : ℤ) :
    IsInvertible (𝒫).presheaf (𝒫).ringCatIsSheaf (twist m) :=
  Stacks.AlgebraicGeometry.ProjDegreeOne.isInvertible_twistingSheaf 𝒢
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) R) m

theorem picardClass_twistingSheaf_add (m m' : ℤ) :
    (𝒫).picardClass (twist (m + m')) (isInvertible_twistingSheaf R n (m + m')) =
      (𝒫).picardClass (twist m) (isInvertible_twistingSheaf R n m) +
      (𝒫).picardClass (twist m') (isInvertible_twistingSheaf R n m') := by
  let := isInvertible_twistingSheaf R n m
  let := isInvertible_twistingSheaf R n m'
  have htensor := isInvertible_tensorSheaf (𝒫).presheaf (𝒫).ringCatIsSheaf (twist m) (twist m')
  refine Eq.trans ?_ (Scheme.picardClass_tensorSheaf _ _ _ _ _ htensor).symm
  refine (Scheme.picardClass_eq_iff _ _ _ (isInvertible_twistingSheaf R n (m + m')) htensor).mpr ⟨?_⟩
  have hcover : Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.DegreeOneCover 𝒢 :=
    Stacks.AlgebraicGeometry.ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top 𝒢
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) R)
  exact (Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso 𝒢 hcover m m').symm

/-- The class of `O(m)` is additive in the integer twist. -/
def twistPicardHom : ℤ →+ (𝒫).picardGroup :=
  AddMonoidHom.mk'
    (fun m => (𝒫).picardClass (twist m) (isInvertible_twistingSheaf R n m))
    (picardClass_twistingSheaf_add R n)

end SemaevGeometry.StacksProjectiveTwist

#print axioms SemaevGeometry.StacksProjectiveTwist.twistPicardHom
