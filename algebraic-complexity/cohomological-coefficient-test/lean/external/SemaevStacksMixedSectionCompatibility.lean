module

public import SemaevStacksMixedMultiplication
public import SemaevStacksFoldSectionMultiplication
public import SemaevStacksMixedWeightedSection
public import SemaevStacksP1SectionProduct

/-! The weighted coefficient map comes from a homogeneous product section. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Polynomial
open SemaevGeometry.StacksP1
open Stacks.ProjectiveCohomology
open Stacks.PullbackTensorCoherence (oneSec)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra strictModules

variable {K : Type u} [Field K]
variable {U V : Type u}

/-- The same tensor comparison is used for multiplication by every monomial
in the retained face. -/
def foldMixedTensorIso {n : ℕ} (e : U ⊕ V ≃ Fin n) (a b d : ℕ) :
    (let X := (foldProduct (coefficientLine K) n).left
     letI : MonoidalCategory X.Modules := strictModules X;
     foldBox (coefficientLine K) (mixedFactors K e (a+d) b) ⊗
       foldBox (coefficientLine K) (fun _ : Fin n => twistingSheaf (polyGrading K 1) (d : ℤ))) ≅
      foldBox (coefficientLine K) (mixedFactors K e a (b+d)) :=
  foldBoxTensorIso (coefficientLine K) (fun i =>
    coefficientTwistTensorIso (R := K) (mixedTwistDegree e (a+d) b i)
      (mixedTwistDegree e a (b+d) i) d (mixedTwistDegree_add e a b d i))


set_option maxRecDepth 2500 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- This pure weighted term induces the product of the corresponding multiplication maps. -/
theorem mixedProductMultiply_eq_sectionMultiply {n : ℕ} (e : U ⊕ V ≃ Fin n)
    (a b d : ℕ) (p : Fin n → K[X]) :
    mixedProductMultiply e a b d p =
      sectionMultiply (foldBox (coefficientLine K) (mixedFactors K e (a+d) b))
        (mixedProductSection d p) ≫ (foldMixedTensorIso e a b d).hom := by
  let X := coefficientLine K
  let F := mixedFactors K e (a+d) b
  let G := mixedFactors K e a (b+d)
  let L : Fin n → X.left.Modules := fun _ => twistingSheaf (polyGrading K 1) (d : ℤ)
  let s (i : Fin n) : 𝟙_ X.left.Modules ⟶ L i :=
    (L i).unitHomEquiv.symm (homogenizedSections d (p i))
  let compare (i : Fin n) : F i ⊗ L i ≅ G i :=
    coefficientTwistTensorIso (R := K) _ _ d (mixedTwistDegree_add e a b d i)
  let m (i : Fin n) : F i ⟶ G i :=
    twistMultiply _ _ d (mixedTwistDegree_add e a b d i) (p i)
  let result (i : Fin n) : F i ⟶ G i := sectionMultiply (F i) (s i) ≫ (compare i).hom
  have factor : m = result := funext fun i =>
    twistMultiply_eq_sectionMultiply _ _ d (mixedTwistDegree_add e a b d i) (p i)
  exact (congrArg (foldMap X) factor).trans (foldMap_sectionMultiply X compare s)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sheaf map for the weighted expansion is multiplication by the summed section. -/
theorem mixedSectionMultiply_eq_sectionMultiply {n : ℕ} {J : Type*} (e : U ⊕ V ≃ Fin n)
    (a b d : ℕ) (i : V) (s : Finset J) (c : J → K) (p : J → Fin n → K[X]) :
    mixedSectionMultiply e a b d i s c p =
      sectionMultiply (foldBox (coefficientLine K) (mixedFactors K e (a+d) b))
        (mixedWeightedSection e d i s c p) ≫ (foldMixedTensorIso e a b d).hom := by
  unfold mixedSectionMultiply mixedWeightedSection
  rw [sectionMultiply_finset_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => mixedProductMultiply_eq_sectionMultiply e a b d _


end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.mixedSectionMultiply_eq_sectionMultiply
