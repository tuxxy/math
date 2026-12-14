module

public import SemaevStacksP1HomogeneousSections
public import SemaevStacksFoldSectionReadout
public import SemaevStacksSectionValue

/-! Global product sections of a weighted homogeneous monomial expansion. -/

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

/-- The degree-d product twist, before multiplication into the target twist. -/
abbrev homogeneousProductTwist (K : Type u) [Field K] (n d : ℕ) :=
  foldBox (coefficientLine K) (fun _ : Fin n => twistingSheaf (polyGrading K 1) (d : ℤ))

set_option backward.isDefEq.respectTransparency false in
/-- The external product of the homogenized polynomials as a map out of the structure sheaf. -/
def mixedProductSection {n : ℕ} (d : ℕ) (p : Fin n → K[X]) :
    𝟙_ (foldProduct (coefficientLine K) n).left.Modules ⟶ homogeneousProductTwist K n d :=
  foldSectionHom (coefficientLine K) (fun i => (twistingSheaf (polyGrading K 1) (d : ℤ)).unitHomEquiv.symm
    (homogenizedSections d (p i)))

set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous section of the retained source, expanded by its weighted monomials. -/
def mixedWeightedSection {n : ℕ} {J : Type*} (e : U ⊕ V ≃ Fin n) (d : ℕ)
    (i : V) (s : Finset J) (c : J → K) (p : J → Fin n → K[X]) :
    𝟙_ (foldProduct (coefficientLine K) n).left.Modules ⟶ homogeneousProductTwist K n d :=
  ∑ j ∈ s, mixedProductSection d (Function.update (p j) (e (.inr i)) (c j • p j (e (.inr i))))

set_option backward.isDefEq.respectTransparency false in
/-- The pure section has the global value formed from the homogeneous coordinate sections. -/
theorem mixedProductSection_eval_top {n : ℕ} (d : ℕ) (p : Fin n → K[X]) :
    (mixedProductSection d p).val.app (op ⊤)
      (oneSec (foldProduct (coefficientLine K) n).left.toRingedSpace (op ⊤)) =
      foldSection (coefficientLine K) (fun _ => twistingSheaf (polyGrading K 1) (d : ℤ))
        (fun i => degreeSection (polyGrading K 1) d
          ⟨(p i).homogenize d, Polynomial.isHomogeneous_homogenize (p i)⟩) := by
  let F : Fin n → (coefficientLine K).left.Modules :=
    fun _ => twistingSheaf (polyGrading K 1) (d : ℤ)
  let s (i : Fin n) : 𝟙_ (coefficientLine K).left.Modules ⟶ F i :=
    (F i).unitHomEquiv.symm (homogenizedSections d (p i))
  refine (foldSectionHom_app_one (coefficientLine K) s).trans ?_
  apply congrArg (foldSection (coefficientLine K) F)
  funext i
  exact (congrArg (fun t : (F i).sections => t.eval (op ⊤))
    ((F i).unitHomEquiv.apply_symm_apply (homogenizedSections d (p i)))).trans
    (homogenizedSections_eval_top d (p i))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted sum has the global value given by its homogeneous factor sections. -/
theorem mixedWeightedSection_eval_top {n : ℕ} {J : Type*} (e : U ⊕ V ≃ Fin n) (d : ℕ)
    (i : V) (s : Finset J) (c : J → K) (p : J → Fin n → K[X]) :
    (mixedWeightedSection e d i s c p).val.app (op ⊤)
      (oneSec (foldProduct (coefficientLine K) n).left.toRingedSpace (op ⊤)) =
      ∑ j ∈ s, foldSection (coefficientLine K) (fun _ => twistingSheaf (polyGrading K 1) (d : ℤ))
        (fun ℓ =>
          let f := Function.update (p j) (e (.inr i)) (c j • p j (e (.inr i))) ℓ
          degreeSection (polyGrading K 1) d ⟨f.homogenize d, Polynomial.isHomogeneous_homogenize f⟩) := by
  let L := homogeneousProductTwist K n d
  let f (j : J) := Function.update (p j) (e (.inr i)) (c j • p j (e (.inr i)))
  let m (j : J) := mixedProductSection d (f j)
  change (L.unitHomEquiv (∑ j ∈ s, m j)).eval (op ⊤) = _
  refine (sectionHom_eval_top_sum L s m).trans ?_
  exact Finset.sum_congr rfl fun j _ => mixedProductSection_eval_top d (f j)

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.mixedProductSection_eval_top
#print axioms SemaevGeometry.StacksProduct.mixedWeightedSection_eval_top
