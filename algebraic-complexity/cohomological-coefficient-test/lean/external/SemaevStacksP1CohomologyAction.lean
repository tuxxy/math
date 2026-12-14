module

public import SemaevStacksP1
public import SemaevStacksP1Multiplication
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.SerreSheafFunctoriality

/-! Bounded affine polynomial coordinates for the action on projective-line cohomology. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open Stacks.ProjectiveCohomology Stacks.ProjectiveSpace.Cohomology

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SemaevGeometry.StacksP1

variable {R : Type u} [CommRing R]

private theorem polyOfLaurent_shift {n : ℕ} (a : Fin (n + 1) → ℤ) (c : R)
    (ha : ∀ i, 0 ≤ a i) (g : (Fin (n + 1) → ℤ) →₀ R)
    (hg : ∀ b ∈ g.support, ∀ i, 0 ≤ b i) :
    polyOfLaurent (c • Finsupp.mapDomain (fun b => a + b) g) =
      MvPolynomial.monomial (laurentToNatExp a) c * polyOfLaurent g := by
  classical
  let L := (polyOfLaurentLinear R n).comp
    (c • Finsupp.lmapDomain R R (fun b => a + b))
  change L g = _
  calc
    L g = ∑ b ∈ g.support, L (Finsupp.single b (g b)) := by
      have h := congrArg L (Finsupp.sum_single g)
      rw [Finsupp.sum, map_sum] at h
      exact h.symm
    _ = _ := by
      rw [polyOfLaurent, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      change polyOfLaurentLinear R n (c • Finsupp.mapDomain (fun b => a + b)
        (Finsupp.single b (g b))) = _
      rw [Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul,
        polyOfLaurentLinear_apply, polyOfLaurent,
        Finsupp.sum_single_index (by simp), MvPolynomial.monomial_mul_monomial]
      congr 2
      ext i
      simp only [laurentToNatExp_apply, Finsupp.add_apply, Pi.add_apply]
      exact (Int.toNat_add (ha i) (hg b hb i))

private theorem polyOfLaurent_mul {n : ℕ} {d e : ℤ}
    (f : twistChart R n d (∅ : Set (Fin (n + 1))))
    (g : twistChart R n e (∅ : Set (Fin (n + 1)))) :
    polyOfLaurent (laurentMul f.val g.val) = polyOfLaurent f.val * polyOfLaurent g.val := by
  classical
  have hf : ∀ a ∈ f.val.support, ∀ i, 0 ≤ a i := by
    intro a ha i
    exact ((mem_twistChart.mp f.property ha).2 i (by simp))
  have hg : ∀ b ∈ g.val.support, ∀ i, 0 ≤ b i := by
    intro b hb i
    exact ((mem_twistChart.mp g.property hb).2 i (by simp))
  rw [laurentMul_apply, ← polyOfLaurentLinear_apply, map_sum]
  have h : polyOfLaurent f.val =
      ∑ a ∈ f.val.support, MvPolynomial.monomial (laurentToNatExp a) (f.val a) := rfl
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [polyOfLaurentLinear_apply]
  exact polyOfLaurent_shift a (f.val a) (hf a ha) g.val hg

private theorem chartOfHomogenize (a : ℕ) (p : R[X]) :
    chartOfHomogeneous R 1 (p.homogenize a) (Polynomial.isHomogeneous_homogenize p) =
      polynomialChart a p := by
  unfold chartOfHomogeneous polynomialChart
  rfl

private theorem polyOfLaurent_polynomialChart (a : ℕ) (p : R[X]) :
    polyOfLaurent (polynomialChart a p).val = p.homogenize a := by
  rw [← chartOfHomogenize]
  exact polyOfLaurent_chartOfHomogeneous R 1 _ _

/-- Bounded multiplication in the affine chart is homogeneous multiplication. -/
theorem chartMul_polynomialChart (a d : ℕ) (F p : R[X])
    (hF : F.natDegree ≤ d) (hp : p.natDegree ≤ a) :
    chartMul (polynomialChart d F) (by omega : (a : ℤ) + (d : ℤ) = ((a+d : ℕ) : ℤ))
      (∅ : Set (Fin 2)) (polynomialChart a p) = polynomialChart (a+d) (F*p) := by
  let e := twistChartEmptyLinearEquiv (R := R) 1 (Int.natCast_nonneg (a+d))
  apply e.injective
  apply Subtype.ext
  rw [coe_twistChartEmptyLinearEquiv, coe_twistChartEmptyLinearEquiv, chartMul_coe,
    polyOfLaurent_mul, polyOfLaurent_polynomialChart, polyOfLaurent_polynomialChart,
    polyOfLaurent_polynomialChart]
  simpa only [Nat.add_comm] using (Polynomial.homogenize_mul F p hF hp).symm


private theorem mem_degreeLT_succ_iff_natDegree_le (a : ℕ) (p : R[X]) :
    p ∈ Polynomial.degreeLT R (a+1) ↔ p.natDegree ≤ a := by
  rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE, Polynomial.natDegree_le_iff_degree_le]

/-- A member of the bounded polynomial space has the indicated degree bound. -/
theorem natDegree_le_bounded {a : ℕ} (p : Polynomial.degreeLT R (a+1)) :
    p.val.natDegree ≤ a :=
  (mem_degreeLT_succ_iff_natDegree_le a p.val).mp p.property

/-- Multiplication by a polynomial of degree at most `d`, on degree-bounded rows. -/
@[expose] def boundedMultiply (a d : ℕ) (F : R[X]) (hF : F.natDegree ≤ d) :
    Polynomial.degreeLT R (a+1) →ₗ[R] Polynomial.degreeLT R (a+d+1) where
  toFun p := ⟨F*p.val, by
    exact (mem_degreeLT_succ_iff_natDegree_le (a+d) (F*p.val)).mpr
      ((Polynomial.natDegree_mul_le_of_le hF (natDegree_le_bounded p)).trans_eq (Nat.add_comm d a))⟩
  map_add' p q := by ext; simp [mul_add]
  map_smul' c p := by ext; simp

theorem boundedMultiply_val (a d : ℕ) (F : R[X]) (hF : F.natDegree ≤ d)
    (p : Polynomial.degreeLT R (a+1)) :
    (boundedMultiply a d F hF p).val = F*p.val := rfl

theorem boundedMultiply_smul (a d : ℕ) (F : R[X]) (hF : F.natDegree ≤ d)
    (c : R) (hc : (c • F).natDegree ≤ d) :
    boundedMultiply a d (c • F) hc = c • boundedMultiply a d F hF := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  exact smul_mul_assoc c F p.val

/-- The induced map on cohomology of multiplication by the homogenized polynomial. -/
@[expose] def cohomologyMultiply (q : ℕ) (a e : ℤ) (d : ℕ) (h : a + (d : ℤ) = e) (F : R[X]) :
    twistCohomology R 1 a q ⟶ twistCohomology R 1 e q :=
  (ModuleCat.restrictScalars (coeffScalar R 1)).map
    (((Stacks.Cohomology.sectionsFunctor (AlgebraicGeometry.Proj (polyGrading R 1))
      ⊤).rightDerived q).map (twistMultiply a e d h F))


/-- Homogeneous multiplication in the dual Serre chart corresponds to affine multiplication. -/
theorem chartMul_dualPolynomialChart (a d : ℕ) (F p : R[X])
    (hF : F.natDegree ≤ d) (hp : p.natDegree ≤ a) :
    chartMul (polynomialChart d F) (dualDegree_add_of_add 0 (topTwist_add a d))
      (∅ : Set (Fin 2)) (dualPolynomialChart a p) = dualPolynomialChart (a+d) (F*p) := by
  apply Subtype.ext
  rw [chartMul_coe, dualPolynomialChart_val, dualPolynomialChart_val]
  have h := congrArg Subtype.val (chartMul_polynomialChart a d F p hF hp)
  rw [chartMul_coe] at h
  exact h

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Under the degree-zero Serre identification, cohomology sees ordinary bounded multiplication. -/
theorem h0Bounded_cohomologyMultiply (a d : ℕ) (F : R[X]) (hF : F.natDegree ≤ d)
    (x : twistCohomology R 1 (a : ℤ) 0) :
    h0Bounded (a+d) (cohomologyMultiply 0 (a : ℤ) ((a+d : ℕ) : ℤ) d (by omega) F x) =
      boundedMultiply a d F hF (h0Bounded a x) := by
  let A := (a : ℤ)
  let E := ((a+d : ℕ) : ℤ)
  have h : A + (d : ℤ) = E := by dsimp [A, E]
  have hm :
      (serreTwistCohomology R 0 E).degreeZero.hom (cohomologyMultiply 0 A E d h F x) =
        chartMul (polynomialChart d F) h (∅ : Set (Fin 2))
          ((serreTwistCohomology R 0 A).degreeZero.hom x) := by
    have hSerre := serreTwistCohomology_degreeZero_mul R 0 (F.homogenize d)
      (Polynomial.isHomogeneous_homogenize F) h
    let c := chartOfHomogeneous R 1 (F.homogenize d) (Polynomial.isHomogeneous_homogenize F)
    let v := (serreTwistCohomology R 0 A).degreeZero.hom x
    have evaluated :
        (serreTwistCohomology R 0 E).degreeZero.hom (cohomologyMultiply 0 A E d h F x) =
          chartMul c h (∅ : Set (Fin 2)) v :=
      congrArg (fun m => m x) hSerre
    exact evaluated.trans (congrArg (fun y => chartMul y h (∅ : Set (Fin 2)) v) (chartOfHomogenize d F))
  apply (boundedPolynomialChart (a+d)).injective
  rw [boundedPolynomialChart_h0Bounded, hm, ← boundedPolynomialChart_h0Bounded a x,
    boundedPolynomialChart_apply, boundedPolynomialChart_apply]
  exact chartMul_polynomialChart a d F (h0Bounded a x).val hF
    (natDegree_le_bounded (h0Bounded a x))

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplication in degree one acts on the raw Serre chart by the dual map. -/
theorem cohomologyMultiply_dualChart (a d : ℕ) (F : R[X])
    (x : twistCohomology R 1 (topTwist (a+d)) 1) :
    (serreTwistCohomology R 0 (topTwist a)).degreeTop.hom
        (cohomologyMultiply 1 (topTwist (a+d)) (topTwist a) d (topTwist_add a d) F x) =
      (chartMul (polynomialChart d F) (dualDegree_add_of_add 0 (topTwist_add a d))
        (∅ : Set (Fin 2))).dualMap
        ((serreTwistCohomology R 0 (topTwist (a+d))).degreeTop.hom x) := by
  let h := topTwist_add a d
  let c := chartOfHomogeneous R 1 (F.homogenize d) (Polynomial.isHomogeneous_homogenize F)
  let l := (serreTwistCohomology R 0 (topTwist (a+d))).degreeTop.hom x
  have hSerre := serreTwistCohomology_degreeTop_mul R 0 (F.homogenize d)
    (Polynomial.isHomogeneous_homogenize F) h
  have evaluated :
      (serreTwistCohomology R 0 (topTwist a)).degreeTop.hom
          (cohomologyMultiply 1 (topTwist (a+d)) (topTwist a) d h F x) =
        (chartMul c (dualDegree_add_of_add 0 h) (∅ : Set (Fin 2))).dualMap l :=
    congrArg (fun m => m x) hSerre
  exact evaluated.trans (congrArg
    (fun y => (chartMul y (dualDegree_add_of_add 0 h) (∅ : Set (Fin 2))).dualMap l)
    (chartOfHomogenize d F))


end SemaevGeometry.StacksP1

#print axioms SemaevGeometry.StacksP1.h0Bounded_cohomologyMultiply
#print axioms SemaevGeometry.StacksP1.cohomologyMultiply_dualChart
