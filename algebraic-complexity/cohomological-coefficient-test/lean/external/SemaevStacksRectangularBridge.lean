module

public import SemaevStacksMixedCoefficients
public import SemaevStacksRetainedSectionMultiply
public import SemaevRectangularTensor

/-! Agreement of the paper's retained coefficient map with the mixed projective cohomology map. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open SemaevLastFall SemaevLastFall.RectangularTensor
open SemaevGeometry.StacksP1 SemaevGeometry.StacksProduct
open Stacks.CechKunneth

universe u

namespace SemaevGeometry.StacksProduct

open scoped Classical

variable {K σ : Type u} [Field K] [Fintype σ]
variable {selected tested : Finset σ} {n : ℕ}

private theorem boundedMultiply_monomial (a d e : ℕ) (he : e ≤ d) :
    boundedMultiply a d ((X : K[X]) ^ e) ((Polynomial.natDegree_X_pow_le e).trans he) =
      RectangularTensor.multiply a d e he := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [boundedMultiply_val]
  rfl

omit [Fintype σ] in
/-- Each retained monomial factor obeys the source polynomial's degree bound. -/
theorem retainedMonomialFactors_fits (p : MvPolynomial σ K) (d : ℕ)
    (axes : Fin n ≃ SliceExterior (selected \ tested))
    (fits : ∀ v ∈ p.support, ∀ i, v i ≤ d) (v : σ →₀ ℕ) (hv : v ∈ p.support)
    (i : Fin n) :
    (retainedMonomialFactors (K := K) axes v i).natDegree ≤ d :=
  (Polynomial.natDegree_X_pow_le _).trans (fits v hv (axes i).val)

omit [Fintype σ] in
/-- The weighted product of the univariate maps is the actual separated source map. -/
theorem retainedSourceMap_eq_sum (p : MvPolynomial σ K) (included : tested ⊆ selected)
    (axes : Fin n ≃ SliceExterior (selected \ tested)) (a b d : ℕ)
    (fits : ∀ v ∈ p.support, ∀ i, v i ≤ d) :
    separatedSourceMap p selected tested a b d fits =
      ∑ v ∈ (p.support.filter (onFrozenSourceFace selected tested d)).attach,
        p.coeff v.val • mixedCoordinateMultiply (retainedCoordinateOrder included axes) a b d
          (retainedMonomialFactors axes v.val)
          (retainedMonomialFactors_fits p d axes fits v.val (Finset.mem_filter.mp v.property).1) := by
  classical
  unfold separatedSourceMap
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  simp only [mixedCoordinateMultiply, retainedMonomialFactors, retainedCoordinateOrder, Equiv.trans_apply,
    Equiv.apply_symm_apply, retainedAxisEquiv_inl_val, retainedAxisEquiv_inr_val]
  congr 1

variable [IsSeparated (projectiveLineOver K)] [QuasiCompact (projectiveLineOver K)]

omit [Fintype σ] in
set_option maxRecDepth 2400 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Geometric injectivity of this map transfers to the source map in Section 4. -/
theorem injective_retainedSourceMap (p : MvPolynomial σ K) (included : tested ⊆ selected)
    (axes : Fin n ≃ SliceExterior (selected \ tested)) (a b d : ℕ)
    (fits : ∀ v ∈ p.support, ∀ i, v i ≤ d) (i : SliceExterior selected)
    (injective :
      let Z := foldProduct (coefficientLine K) n
      let degree := ∑ i, mixedCohomologyDegree (retainedCoordinateOrder included axes) i
      Function.Injective ((Hfunctor Z.left.ringCatSheaf ⊤ degree).map
        (retainedSectionMultiply p included axes a b d i))) :
    Function.Injective (separatedSourceMap p selected tested a b d fits) := by
  let e := retainedCoordinateOrder included axes
  let Z := foldProduct (coefficientLine K) n
  let q := ∑ i, mixedCohomologyDegree e i
  let m := retainedSectionMultiply p included axes a b d i
  let E := mixedCoefficientIso (K := K) e (a+d) b
  let E' := mixedCoefficientIso (K := K) e a (b+d)
  let D := cohomologyMap Z.hom q m
  have mono : Function.Injective D :=
    injective_cohomologyMap_of_Hfunctor Z.hom q m injective
  have commute (z : cohomologyK Z.hom (foldBox (coefficientLine K) (mixedFactors K e (a+d) b)) q) :
      E' (D z) = separatedSourceMap p selected tested a b d fits (E z) := by
    rw [retainedSourceMap_eq_sum p included axes a b d fits]
    exact mixedCoefficientIso_sectionMultiply e a b d i
      (p.support.filter (onFrozenSourceFace selected tested d)).attach
      (fun v => p.coeff v.val) (fun v => retainedMonomialFactors axes v.val)
      (fun v => retainedMonomialFactors_fits p d axes fits v.val (Finset.mem_filter.mp v.property).1) z
  intro x y eq
  obtain ⟨z, rfl⟩ := E.surjective x
  obtain ⟨w, rfl⟩ := E.surjective y
  apply congrArg E
  apply mono
  apply E'.injective
  rw [commute, commute]
  exact eq

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.injective_retainedSourceMap
