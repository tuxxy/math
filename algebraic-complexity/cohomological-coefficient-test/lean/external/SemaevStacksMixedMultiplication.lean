module

public import SemaevStacksP1
public import SemaevStacksP1Multiplication
public import SemaevStacksFoldBox

/-! The source and target twists and their actual weighted multiplication maps. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Polynomial
open SemaevGeometry.StacksP1
open Stacks.ProjectiveCohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SemaevGeometry.StacksProduct

variable {K : Type u} [Field K]
variable {A B : Type u} {n : ℕ}

/-- The tested coordinates use the negative twists, and exterior coordinates the positive twists. -/
@[expose] def mixedTwistDegree (e : A ⊕ B ≃ Fin n) (a b : ℕ) (i : Fin n) : ℤ :=
  (e.symm i).elim (fun _ => topTwist a) (fun _ => b)

@[expose] def mixedCohomologyDegree (e : A ⊕ B ≃ Fin n) (i : Fin n) : ℕ :=
  (e.symm i).elim (fun _ => 1) (fun _ => 0)

theorem sum_mixedCohomologyDegree [Fintype A] [Fintype B] (e : A ⊕ B ≃ Fin n) :
    ∑ i, mixedCohomologyDegree e i = Fintype.card A := by
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp [mixedCohomologyDegree]

abbrev mixedFactors (K : Type u) [Field K] (e : A ⊕ B ≃ Fin n) (a b : ℕ)
    (i : Fin n) : (coefficientLine K).left.Modules :=
  twistingSheaf (polyGrading K 1) (mixedTwistDegree e a b i)

/-- Adding the homogeneous degree matches the source and target twist on each axis. -/
theorem mixedTwistDegree_add (e : A ⊕ B ≃ Fin n) (a b d : ℕ) (i : Fin n) :
    mixedTwistDegree e (a+d) b i + (d : ℤ) = mixedTwistDegree e a (b+d) i := by
  rcases h : e.symm i with x | x
  · simp only [mixedTwistDegree, h, Sum.elim_inl, topTwist_add]
  · simp only [mixedTwistDegree, h, Sum.elim_inr, Nat.cast_add]

/-- Multiplication by a pure product of the homogenized factor polynomials. -/
@[expose] def mixedProductMultiply (e : A ⊕ B ≃ Fin n) (a b d : ℕ) (p : Fin n → K[X]) :
    foldBox (coefficientLine K) (mixedFactors K e (a+d) b) ⟶
      foldBox (coefficientLine K) (mixedFactors K e a (b+d)) :=
  foldMap (coefficientLine K) (fun i => twistMultiply _ _ d (mixedTwistDegree_add e a b d i) (p i))

/-- The actual folded morphism for a finite linear combination of pure products. -/
@[expose] def mixedSectionMultiply {J : Type*} (e : A ⊕ B ≃ Fin n) (a b d : ℕ) (i : B)
    (s : Finset J) (c : J → K) (p : J → Fin n → K[X]) :
    foldBox (coefficientLine K) (mixedFactors K e (a+d) b) ⟶
      foldBox (coefficientLine K) (mixedFactors K e a (b+d)) :=
  ∑ j ∈ s, mixedProductMultiply e a b d
    (Function.update (p j) (e (.inr i)) (c j • p j (e (.inr i))))


end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.sum_mixedCohomologyDegree
#print axioms SemaevGeometry.StacksProduct.mixedSectionMultiply
