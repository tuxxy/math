module

public import SemaevStacksP1BoundedMultiplication
public import SemaevStacksMixedMultiplication
public import SemaevStacksFoldCohomology

/-! The Künneth coordinates of multiplication on mixed projective-line twists. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial TopologicalSpace
open Stacks.CechKunneth Stacks.ProjectiveCohomology Stacks.ProjectiveSpace.Cohomology
open SemaevGeometry.StacksP1 SemaevGeometry.StacksProduct
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open scoped TensorProduct

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SemaevGeometry.StacksProduct

variable {K : Type u} [Field K]
variable {A B : Type u} {n : ℕ}

private theorem mixedFactors_isQuasicoherent (e : A ⊕ B ≃ Fin n) (a b : ℕ) (i : Fin n) :
    (mixedFactors K e a b i).IsQuasicoherent :=
  Stacks.ProjectiveCohomology.isQuasicoherent_twistingSheaf K 1 _

private theorem mixedFactors_isZero (e : A ⊕ B ≃ Fin n) (a b : ℕ) (i : Fin n) (j : ℕ)
    (hj : j ≠ mixedCohomologyDegree e i) :
    IsZero (cohomologyK (projectiveLineOver K) (mixedFactors K e a b i) j) := by
  change IsZero (twistCohomology K 1 (mixedTwistDegree e a b i) j)
  rcases h : e.symm i with x | x
  · simpa only [mixedTwistDegree, h, Sum.elim_inl] using topTwist_isZero (R := K) a j
      (by simpa only [mixedCohomologyDegree, h, Sum.elim_inl] using hj)
  · simpa only [mixedTwistDegree, h, Sum.elim_inr] using nonnegTwist_isZero (R := K) b j
      (by simpa only [mixedCohomologyDegree, h, Sum.elim_inr] using hj)

abbrev angularChartType (K : Type u) [Field K] (a : ℕ) :=
  Module.Dual K ↥(Polynomial.degreeLT K (a+1))

abbrev exteriorChartType (K : Type u) [Field K] (b : ℕ) :=
  ↥(Polynomial.degreeLT K (b+1))

private theorem mixedTwistDegree_inl (e : A ⊕ B ≃ Fin n) (a b : ℕ) (i : A) :
    mixedTwistDegree e a b (e (.inl i)) = topTwist a := by
  simp only [mixedTwistDegree, Equiv.symm_apply_apply, Sum.elim_inl]

private theorem mixedTwistDegree_inr (e : A ⊕ B ≃ Fin n) (a b : ℕ) (i : B) :
    mixedTwistDegree e a b (e (.inr i)) = (b : ℤ) := by
  simp only [mixedTwistDegree, Equiv.symm_apply_apply, Sum.elim_inr]

private theorem mixedCohomologyDegree_inl (e : A ⊕ B ≃ Fin n) (i : A) :
    mixedCohomologyDegree e (e (.inl i)) = 1 := by
  simp only [mixedCohomologyDegree, Equiv.symm_apply_apply, Sum.elim_inl]

private theorem mixedCohomologyDegree_inr (e : A ⊕ B ≃ Fin n) (i : B) :
    mixedCohomologyDegree e (e (.inr i)) = 0 := by
  simp only [mixedCohomologyDegree, Equiv.symm_apply_apply, Sum.elim_inr]

private def angularChartInDegree (a : ℕ) {c : ℤ} {q : ℕ} (hc : c = topTwist a) (hq : q = 1) :
    twistCohomology K 1 c q ≃ₗ[K] angularChartType K a := by
  subst c
  subst q
  exact h1BoundedDual (R := K) a

private def exteriorChartInDegree (a : ℕ) {c : ℤ} {q : ℕ} (hc : c = (a : ℤ)) (hq : q = 0) :
    twistCohomology K 1 c q ≃ₗ[K] exteriorChartType K a := by
  subst c
  subst q
  exact h0Bounded (R := K) a

set_option backward.isDefEq.respectTransparency false in
private def angularChart (e : A ⊕ B ≃ Fin n) (a b : ℕ) (i : A) :
    cohomologyK (projectiveLineOver K) (mixedFactors K e a b (e (.inl i)))
      (mixedCohomologyDegree e (e (.inl i))) ≃ₗ[K] angularChartType K a :=
  angularChartInDegree a (mixedTwistDegree_inl e a b i) (mixedCohomologyDegree_inl e i)

set_option backward.isDefEq.respectTransparency false in
private def exteriorChart (e : A ⊕ B ≃ Fin n) (a b : ℕ) (i : B) :
    cohomologyK (projectiveLineOver K) (mixedFactors K e a b (e (.inr i)))
      (mixedCohomologyDegree e (e (.inr i))) ≃ₗ[K] exteriorChartType K b :=
  exteriorChartInDegree b (mixedTwistDegree_inr e a b i) (mixedCohomologyDegree_inr e i)

private theorem angularChartInDegree_map (a d : ℕ) (p : K[X]) (fits : p.natDegree ≤ d)
    {c c' : ℤ} {q : ℕ} (hc : c = topTwist (a+d)) (hc' : c' = topTwist a) (hq : q = 1)
    (h : c + (d : ℤ) = c') (x : twistCohomology K 1 c q) :
    angularChartInDegree a hc' hq (cohomologyMultiply q c c' d h p x) =
      (boundedMultiply a d p fits).dualMap (angularChartInDegree (a+d) hc hq x) := by
  subst c
  subst c'
  subst q
  apply LinearMap.ext
  intro v
  exact h1BoundedDual_cohomologyMultiply a d p fits x v

private theorem exteriorChartInDegree_map (b d : ℕ) (p : K[X]) (fits : p.natDegree ≤ d)
    {c c' : ℤ} {q : ℕ} (hc : c = (b : ℤ)) (hc' : c' = ((b+d : ℕ) : ℤ)) (hq : q = 0)
    (h : c + (d : ℤ) = c') (x : twistCohomology K 1 c q) :
    exteriorChartInDegree (b+d) hc' hq (cohomologyMultiply q c c' d h p x) =
      boundedMultiply b d p fits (exteriorChartInDegree b hc hq x) := by
  subst c
  subst c'
  subst q
  exact h0Bounded_cohomologyMultiply b d p fits x

/-- The corresponding factorwise multiplication on the mixed polynomial coordinates. -/
@[expose] def mixedCoordinateMultiply (e : A ⊕ B ≃ Fin n) (a b d : ℕ)
    (p : Fin n → K[X]) (fits : ∀ i, (p i).natDegree ≤ d) :
    ((⨂[K] _ : A, angularChartType K (a+d)) ⊗[K] (⨂[K] _ : B, exteriorChartType K b)) →ₗ[K]
      ((⨂[K] _ : A, angularChartType K a) ⊗[K] (⨂[K] _ : B, exteriorChartType K (b+d))) :=
  TensorProduct.map
    (PiTensorProduct.map (fun i : A =>
      (boundedMultiply a d (p (e (.inl i))) (fits _)).dualMap))
    (PiTensorProduct.map (fun i : B => boundedMultiply b d (p (e (.inr i))) (fits _)))

private theorem factor_update_fits (d : ℕ) (p : Fin n → K[X]) (fits : ∀ i, (p i).natDegree ≤ d)
    (i : Fin n) (c : K) (j : Fin n) :
    (Function.update p i (c • p i) j).natDegree ≤ d := by
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using (Polynomial.natDegree_smul_le c (p i)).trans (fits i)
  · simpa only [Function.update_of_ne h] using fits j

/-- A coefficient of a product monomial can be included in any one exterior factor. -/
private theorem mixedCoordinateMultiply_update (e : A ⊕ B ≃ Fin n) (a b d : ℕ) (i : B) (c : K)
    (p : Fin n → K[X]) (fits : ∀ j, (p j).natDegree ≤ d) :
    mixedCoordinateMultiply e a b d (Function.update p (e (.inr i)) (c • p (e (.inr i))))
      (factor_update_fits d p fits (e (.inr i)) c) =
    c • mixedCoordinateMultiply e a b d p fits := by
  classical
  let right := fun j : B => boundedMultiply b d (p (e (.inr j))) (fits _)
  have equalLeft (j : A) : e (.inl j) ≠ e (.inr i) := fun h => by
    cases e.injective h
  have equalRight : (fun j : B => boundedMultiply b d
      (Function.update p (e (.inr i)) (c • p (e (.inr i))) (e (.inr j)))
      (factor_update_fits d p fits (e (.inr i)) c (e (.inr j)))) =
      Function.update right i (c • right i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      exact boundedMultiply_smul b d (p (e (.inr i))) (fits _) c _
    · have h' : e (.inr j) ≠ e (.inr i) := fun he => h (Sum.inr.inj (e.injective he))
      simp only [Function.update_of_ne h, Function.update_of_ne h', right]
  unfold mixedCoordinateMultiply
  simp only [Function.update_of_ne (equalLeft _)]
  rw [equalRight, PiTensorProduct.map_update_smul, Function.update_eq_self,
    TensorProduct.map_smul_right]

variable [lineSeparated : IsSeparated (projectiveLineOver K)]
  [lineQuasiCompact : QuasiCompact (projectiveLineOver K)]

private instance coefficientLine_isSeparated : IsSeparated (coefficientLine K).hom :=
  lineSeparated

private instance coefficientLine_quasiCompact : QuasiCompact (coefficientLine K).hom :=
  lineQuasiCompact

set_option backward.isDefEq.respectTransparency false in
/-- Künneth and single-factor Serre pairings in the order used by the rectangular test. -/
def mixedCoefficientIso (e : A ⊕ B ≃ Fin n) (a b : ℕ) :
    cohomologyK (foldProduct (coefficientLine K) n).hom
      (foldBox (coefficientLine K) (mixedFactors K e a b)) (∑ i, mixedCohomologyDegree e i) ≃ₗ[K]
        (⨂[K] _ : A, angularChartType K a) ⊗[K] (⨂[K] _ : B, exteriorChartType K b) :=
  (foldCohomologyIso (coefficientLine K) (mixedFactors K e a b)
    (mixedCohomologyDegree e) (mixedFactors_isQuasicoherent e a b)
    (mixedFactors_isZero e a b)).trans
      (separateTensor e _ _ (angularChart e a b) (exteriorChart e a b))


set_option maxRecDepth 2500 in
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the product coordinates, angular factors see dual multiplication and exterior
factors see ordinary multiplication. -/
theorem mixedCoefficientIso_productMultiply (e : A ⊕ B ≃ Fin n) (a b d : ℕ)
    (p : Fin n → K[X]) (fits : ∀ i, (p i).natDegree ≤ d)
    (z : cohomologyK (foldProduct (coefficientLine K) n).hom
      (foldBox (coefficientLine K) (mixedFactors K e (a+d) b))
      (∑ i, mixedCohomologyDegree e i)) :
    mixedCoefficientIso e a (b+d)
      (cohomologyMap (foldProduct (coefficientLine K) n).hom
        (∑ i, mixedCohomologyDegree e i) (mixedProductMultiply e a b d p) z) =
      TensorProduct.map
        (PiTensorProduct.map (fun i : A =>
          (boundedMultiply a d (p (e (.inl i))) (fits (e (.inl i)))).dualMap))
        (PiTensorProduct.map (fun i : B =>
          boundedMultiply b d (p (e (.inr i))) (fits (e (.inr i)))))
        (mixedCoefficientIso e (a+d) b z) := by
  let Q := mixedCohomologyDegree e
  let F := mixedFactors K e (a+d) b
  let G := mixedFactors K e a (b+d)
  let m : ∀ i, F i ⟶ G i := fun i =>
    twistMultiply _ _ d (mixedTwistDegree_add e a b d i) (p i)
  let C (i : Fin n) := (cohomologyMap (projectiveLineOver K) (Q i) (m i)).hom
  have hA (i : A) (x : cohomologyK (projectiveLineOver K) (F (e (.inl i))) (Q (e (.inl i)))) :
      angularChart e a (b+d) i (C (e (.inl i)) x) =
        (boundedMultiply a d (p (e (.inl i))) (fits (e (.inl i)))).dualMap
          (angularChart e (a+d) b i x) := by
    exact angularChartInDegree_map a d (p (e (.inl i))) (fits _)
      (mixedTwistDegree_inl e (a+d) b i) (mixedTwistDegree_inl e a (b+d) i)
      (mixedCohomologyDegree_inl e i) (mixedTwistDegree_add e a b d _) x
  have hB (i : B) (x : cohomologyK (projectiveLineOver K) (F (e (.inr i))) (Q (e (.inr i)))) :
      exteriorChart e a (b+d) i (C (e (.inr i)) x) =
        boundedMultiply b d (p (e (.inr i))) (fits (e (.inr i)))
          (exteriorChart e (a+d) b i x) := by
    exact exteriorChartInDegree_map b d (p (e (.inr i))) (fits _)
      (mixedTwistDegree_inr e (a+d) b i) (mixedTwistDegree_inr e a (b+d) i)
      (mixedCohomologyDegree_inr e i) (mixedTwistDegree_add e a b d _) x
  have fold := LinearMap.congr_fun
    (foldCohomologyIso_comp_map (coefficientLine K) F G Q m
      (mixedFactors_isQuasicoherent e (a+d) b) (mixedFactors_isQuasicoherent e a (b+d))
      (mixedFactors_isZero e (a+d) b) (mixedFactors_isZero e a (b+d))) z
  have separate := LinearMap.congr_fun
    (separateTensor_map e _ _ _ _ (angularChart e (a+d) b) (exteriorChart e (a+d) b)
      (angularChart e a (b+d)) (exteriorChart e a (b+d)) C _ _ hA hB)
    (foldCohomologyIso (coefficientLine K) F Q (mixedFactors_isQuasicoherent e (a+d) b)
      (mixedFactors_isZero e (a+d) b) z)
  exact (congrArg (separateTensor e _ _
    (angularChart e a (b+d)) (exteriorChart e a (b+d))) fold).trans separate


set_option maxRecDepth 2500 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The polynomial coefficient map is the map on cohomology for the finite expansion. -/
theorem mixedCoefficientIso_sectionMultiply {J : Type*} (e : A ⊕ B ≃ Fin n) (a b d : ℕ)
    (i : B) (s : Finset J) (c : J → K) (p : J → Fin n → K[X])
    (fits : ∀ j ℓ, (p j ℓ).natDegree ≤ d)
    (z : cohomologyK (foldProduct (coefficientLine K) n).hom
      (foldBox (coefficientLine K) (mixedFactors K e (a+d) b))
      (∑ i, mixedCohomologyDegree e i)) :
    mixedCoefficientIso e a (b+d)
      (cohomologyMap (foldProduct (coefficientLine K) n).hom
        (∑ i, mixedCohomologyDegree e i) (mixedSectionMultiply e a b d i s c p) z) =
      (∑ j ∈ s, c j • mixedCoordinateMultiply e a b d (p j) (fits j))
        (mixedCoefficientIso e (a+d) b z) := by
  change mixedCoefficientIso e a (b+d)
    ((cohomologyMap (foldProduct (coefficientLine K) n).hom (∑ i, mixedCohomologyDegree e i)
      (mixedSectionMultiply e a b d i s c p)).hom z) = _
  rw [mixedSectionMultiply, cohomologyMap_sum_hom, LinearMap.sum_apply, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  let p' := Function.update (p j) (e (.inr i)) (c j • p j (e (.inr i)))
  let h' := factor_update_fits d (p j) (fits j) (e (.inr i)) (c j)
  calc
    _ = mixedCoordinateMultiply e a b d p' h' (mixedCoefficientIso e (a+d) b z) :=
      mixedCoefficientIso_productMultiply e a b d p' h' z
    _ = _ := LinearMap.congr_fun (mixedCoordinateMultiply_update e a b d i (c j) (p j)
      (fits j)) (mixedCoefficientIso e (a+d) b z)

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.mixedCoefficientIso_productMultiply
#print axioms SemaevGeometry.StacksProduct.mixedCoefficientIso_sectionMultiply
