module

public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.SerreComputation
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import SemaevGeometry
import Mathlib.Tactic

/-!
# Grid pairings in projective-line cohomology

A grid pairing on affine polynomials of degree at most `a` is represented
by a class in `H¹(ℙ¹_R, 𝒪(-a-2))` via the canonical Serre computation.

This optional module uses AxiomMath/Stacks commit
`c496df0d9beea9deaeabcea8492605f9a0a2313b` and its Lean 4.35.0 toolchain.
Build `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.SerreComputation`
in that workspace and compile `SemaevGeometry.lean` on the same pin. Check
this module with `lake env lean` there and the directory containing
`SemaevGeometry.olean` on `LEAN_PATH`.
-/

public noncomputable section

namespace SemaevGeometry.StacksP1

open CategoryTheory Polynomial Stacks.ProjectiveSpace.Cohomology Stacks.ProjectiveCohomology

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {R : Type u} [CommRing R]

/-- The twist whose first cohomology is dual to homogeneous degree `a`. -/
def topTwist (a : ℕ) : ℤ := -(a : ℤ) - 2

theorem topTwist_eq_neg (a : ℕ) : topTwist a = -((a : ℤ) + 2) := by
  unfold topTwist
  omega

theorem topTwist_add (a d : ℕ) : topTwist (a+d) + (d : ℤ) = topTwist a := by
  unfold topTwist
  omega

/-- A bounded affine polynomial, homogenized and read by Stacks as a polynomial-chart section. -/
@[expose] def polynomialChart (a : ℕ) (p : R[X]) :
    twistChart R 1 (a : ℤ) (∅ : Set (Fin 2)) :=
  (twistChartEmptyLinearEquiv (R := R) 1 (Int.natCast_nonneg a)).symm
    ⟨p.homogenize a, by
      rw [Int.toNat_natCast]
      exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (Polynomial.isHomogeneous_homogenize p)⟩

/-- Reindex the Laurent chart when its two integral twist degrees coincide. -/
private def chartChange {a b : ℤ} (h : a = b) :
    twistChart R 1 a (∅ : Set (Fin 2)) ≃ₗ[R] twistChart R 1 b (∅ : Set (Fin 2)) :=
  LinearEquiv.ofEq _ _ (congrArg (fun c => twistChart R 1 c (∅ : Set (Fin 2))) h)

private theorem dualTwist (a : ℕ) : -topTwist a - ((1 : ℤ) + 1) = (a : ℤ) := by
  unfold topTwist
  ring

/-- The Serre map from `H¹(P¹, O(-a-2))` to the dual of the bounded affine polynomial chart. -/
def h1Dual (a : ℕ) (x : twistCohomology R 1 (topTwist a) 1) :
    twistChart R 1 (a : ℤ) (∅ : Set (Fin 2)) →ₗ[R] R :=
  ((serreTwistCohomology R 0 (topTwist a)).degreeTop.hom x).comp
    (chartChange (dualTwist a).symm).toLinearMap

/-- Every linear functional on the polynomial chart comes from a first cohomology class. -/
theorem h1Dual_surjective (a : ℕ) : Function.Surjective (h1Dual (R := R) a) := by
  intro ell
  let iso := (serreTwistCohomology R 0 (topTwist a)).degreeTop
  refine ⟨iso.inv (ell.comp (chartChange (dualTwist a)).toLinearMap), ?_⟩
  ext z
  change iso.hom (iso.inv (ell.comp (chartChange (dualTwist a)).toLinearMap))
    (chartChange (dualTwist a).symm z) = ell z
  rw [← ModuleCat.comp_apply, iso.inv_hom_id, ModuleCat.id_apply, LinearMap.comp_apply]
  congr 1

/-- Evaluate a homogeneous chart on the affine chart `(X,1)`. -/
private def dehomogenizeChart (a : ℕ) :
    twistChart R 1 (a : ℤ) (∅ : Set (Fin 2)) →ₗ[R] R[X] :=
  (MvPolynomial.aeval (![(X : R[X]), 1] : Fin 2 → R[X])).toLinearMap.comp
    ((Submodule.subtype _).comp
      (twistChartEmptyLinearEquiv (R := R) 1 (Int.natCast_nonneg a)).toLinearMap)

private theorem dehomogenizeChart_polynomialChart (a : ℕ) (p : R[X]) (hp : p.natDegree ≤ a) :
    dehomogenizeChart a (polynomialChart a p) = p := by
  change MvPolynomial.aeval (![(X : R[X]), 1] : Fin 2 → R[X])
    (↑(twistChartEmptyLinearEquiv (R := R) 1 (Int.natCast_nonneg a)
      (polynomialChart a p)) : MvPolynomial (Fin 2) R) = p
  rw [polynomialChart, LinearEquiv.apply_symm_apply]
  exact Polynomial.aeval_homogenize_X_one p hp

/-- A grid pairing functional determines an actual projective-line cohomology class. -/
theorem exists_h1GridPair [Nontrivial R] (a : ℕ) (g q : R[X]) :
    ∃ x : twistCohomology R 1 (topTwist a) 1,
      ∀ p : R[X], p.natDegree ≤ a →
        h1Dual a x (polynomialChart a p) = SemaevGeometry.gridPair g q p := by
  let ell := (SemaevGeometry.gridPairAgainst g q).comp (dehomogenizeChart a)
  obtain ⟨x, hx⟩ := h1Dual_surjective a ell
  refine ⟨x, fun p hp => ?_⟩
  rw [hx]
  unfold ell
  rw [LinearMap.comp_apply, dehomogenizeChart_polynomialChart _ _ hp]
  change SemaevGeometry.gridPair g p q = SemaevGeometry.gridPair g q p
  rw [SemaevGeometry.gridPair, SemaevGeometry.gridPair, mul_comm p q]


/-- Homogenization as a linear map to the polynomial chart. -/
private def polynomialChartLinear (a : ℕ) : R[X] →ₗ[R] twistChart R 1 (a : ℤ) (∅ : Set (Fin 2)) :=
  (twistChartEmptyLinearEquiv (R := R) 1 (Int.natCast_nonneg a)).symm.toLinearMap.comp
    ((Polynomial.homogenizeLM a).codRestrict _ (fun p => by
      rw [Int.toNat_natCast]
      exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (Polynomial.isHomogeneous_homogenize p)))

private theorem dehomogenizeChart_natDegree (a : ℕ)
    (p : twistChart R 1 (a : ℤ) (∅ : Set (Fin 2))) :
    (dehomogenizeChart a p).natDegree ≤ a := by
  let q := (twistChartEmptyLinearEquiv (R := R) 1 (Int.natCast_nonneg a) p).val
  have hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R ((a : ℤ).toNat) :=
    (twistChartEmptyLinearEquiv (R := R) 1 (Int.natCast_nonneg a) p).property
  have hom : q.IsHomogeneous a := by
    rw [Int.toNat_natCast] at hq
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp hq
  change (MvPolynomial.aeval (![(X : R[X]), 1] : Fin 2 → R[X]) q).natDegree ≤ a
  rw [q.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  have total : j.weight (1 : Fin 2 → ℕ) = a := hom ((MvPolynomial.mem_support_iff).mp hj)
  have hdegree : j.degree = a := by
    rw [Finsupp.degree_eq_weight_one]
    exact total
  have small : j 0 ≤ a := (Finsupp.le_degree _ _).trans_eq hdegree
  have product : j.prod (fun i k => ((![(X : R[X]), 1] : Fin 2 → R[X]) i : R[X]) ^ k) = (X : R[X]) ^ j 0 := by
    rw [Finsupp.prod_fintype j (fun i k => ((![(X : R[X]), 1] : Fin 2 → R[X]) i : R[X]) ^ k)
      (fun _ => pow_zero _), Fin.prod_univ_two]
    simp
  rw [MvPolynomial.aeval_monomial, product, ← C_eq_algebraMap]
  exact (Polynomial.natDegree_C_mul_X_pow_le (q.coeff j) (j 0)).trans small

private theorem polynomialChart_dehomogenizeChart (a : ℕ)
    (p : twistChart R 1 (a : ℤ) (∅ : Set (Fin 2))) :
    polynomialChart a (dehomogenizeChart a p) = p := by
  let e := twistChartEmptyLinearEquiv (R := R) 1 (Int.natCast_nonneg a)
  apply e.injective
  apply Subtype.ext
  let q := (e p).val
  have h : q ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R ((a : ℤ).toNat) := (e p).property
  rw [Int.toNat_natCast] at h
  change (e (e.symm _)).val = (e p).val
  rw [LinearEquiv.apply_symm_apply]
  exact Polynomial.homogenize_eq_of_isHomogeneous
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp h) rfl

/-- Bounded affine polynomials give all of the projective-line polynomial chart. -/
def boundedPolynomialChart (a : ℕ) :
    ↥(Polynomial.degreeLT R (a+1)) ≃ₗ[R] twistChart R 1 (a : ℤ) (∅ : Set (Fin 2)) :=
  LinearEquiv.ofLinearMap ((polynomialChartLinear a).comp (Polynomial.degreeLT R (a+1)).subtype)
    ((dehomogenizeChart a).codRestrict _ (fun c => by
      rw [Polynomial.degreeLT_succ_eq_degreeLE]
      exact Polynomial.mem_degreeLE.mpr (Polynomial.natDegree_le_iff_degree_le.mp
        (dehomogenizeChart_natDegree a c))))
    (LinearMap.ext fun _ => polynomialChart_dehomogenizeChart a _)
    (LinearMap.ext fun p => by
      apply Subtype.ext
      apply dehomogenizeChart_polynomialChart
      let p0 := p.val
      have h : p0 ∈ Polynomial.degreeLT R (a+1) := p.property
      rw [Polynomial.degreeLT_succ_eq_degreeLE] at h
      exact Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp h))

theorem boundedPolynomialChart_apply (a : ℕ) (p : Polynomial.degreeLT R (a+1)) :
    boundedPolynomialChart a p = polynomialChart a p.val := by
  unfold boundedPolynomialChart polynomialChartLinear polynomialChart
  rfl

/-- Actual first cohomology of a negative twist is dual to the bounded affine polynomial space. -/
def h1BoundedDual (a : ℕ) :
    twistCohomology R 1 (topTwist a) 1 ≃ₗ[R] Module.Dual R ↥(Polynomial.degreeLT R (a+1)) :=
  (serreTwistCohomology R 0 (topTwist a)).degreeTop.toLinearEquiv.trans
    (((chartChange (dualTwist a).symm).dualMap).trans (boundedPolynomialChart a).dualMap)

/-- Actual zeroth cohomology of a nonnegative twist is the bounded affine polynomial space. -/
def h0Bounded (a : ℕ) :
    twistCohomology R 1 (a : ℤ) 0 ≃ₗ[R] Polynomial.degreeLT R (a+1) :=
  (serreTwistCohomology R 0 (a : ℤ)).degreeZero.toLinearEquiv.trans (boundedPolynomialChart a).symm

/-- The equivalence uses the grid pairing's original Serre coordinates. -/
theorem h1BoundedDual_apply (a : ℕ) (x : twistCohomology R 1 (topTwist a) 1)
    (p : Polynomial.degreeLT R (a+1)) :
    h1BoundedDual a x p = h1Dual a x (polynomialChart a p.val) := by
  unfold h1BoundedDual h1Dual
  simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  rw [boundedPolynomialChart_apply]
  rfl

/-- A polynomial chart in the degree dual to the negative twist used for a tested axis. -/
def dualPolynomialChart (a : ℕ) (p : R[X]) :
    twistChart R 1 (-topTwist a - ((1 : ℤ) + 1)) (∅ : Set (Fin 2)) :=
  chartChange (dualTwist a).symm (polynomialChart a p)

theorem dualPolynomialChart_val (a : ℕ) (p : R[X]) :
    (dualPolynomialChart a p).val = (polynomialChart a p).val := by
  unfold dualPolynomialChart chartChange
  exact LinearEquiv.coe_ofEq_apply _ _

theorem h1BoundedDual_apply_dualPolynomialChart (a : ℕ) (x : twistCohomology R 1 (topTwist a) 1)
    (p : Polynomial.degreeLT R (a+1)) :
    h1BoundedDual a x p =
      ((serreTwistCohomology R 0 (topTwist a)).degreeTop.hom x) (dualPolynomialChart a p.val) :=
  h1BoundedDual_apply a x p

theorem boundedPolynomialChart_h0Bounded (a : ℕ) (x : twistCohomology R 1 (a : ℤ) 0) :
    boundedPolynomialChart a (h0Bounded a x) = (serreTwistCohomology R 0 (a : ℤ)).degreeZero.hom x := by
  exact (boundedPolynomialChart a).apply_symm_apply
    ((serreTwistCohomology R 0 (a : ℤ)).degreeZero.hom x)

/-- The structure morphism used to form products agrees with the Serre scalar action. -/
abbrev projectiveLineOver (R : Type u) [CommRing R] :
    AlgebraicGeometry.Proj (polyGrading R 1) ⟶ AlgebraicGeometry.Spec (.of R) :=
  Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff R 1

/-- The ground field acts through the structure morphism of the projective line. -/
theorem coeffScalar_eq (R : Type u) [CommRing R] :
    coeffScalar R 1 = ((AlgebraicGeometry.Scheme.ΓSpecIso (.of R)).inv ≫
      (projectiveLineOver R).appTop).hom := rfl

/-- A negative twist used on a tested axis has cohomology concentrated in degree one. -/
theorem topTwist_isZero (a q : ℕ) (hq : q ≠ 1) :
    CategoryTheory.Limits.IsZero (twistCohomology R 1 (topTwist a) q) := by
  cases q with
  | zero =>
    refine ((serreTwistCohomology R 0 (topTwist a)).degreeZero).isZero_iff.2 ?_
    have neg : topTwist a < 0 := by unfold topTwist; omega
    rw [ModuleCat.isZero_iff_subsingleton, twistChart_eq_bot_of_neg (R := R) 1 neg]
    infer_instance
  | succ p => exact (serreTwistCohomology R 0 (topTwist a)).vanishing p hq

/-- A nonnegative twist used on an exterior axis has cohomology concentrated in degree zero. -/
theorem nonnegTwist_isZero (a q : ℕ) (hq : q ≠ 0) :
    CategoryTheory.Limits.IsZero (twistCohomology R 1 (a : ℤ) q) := by
  cases q with
  | zero => exact False.elim (hq rfl)
  | succ p =>
    cases p with
    | zero =>
      refine ((serreTwistCohomology R 0 (a : ℤ)).degreeTop).isZero_iff.2 ?_
      have neg : -(a : ℤ) - (((0 + 1 : ℕ) : ℤ) + 1) < 0 := by omega
      rw [ModuleCat.isZero_iff_subsingleton, twistChart_eq_bot_of_neg (R := R) 1 neg]
      infer_instance
    | succ p => exact (serreTwistCohomology R 0 (a : ℤ)).vanishing (p+1) (by omega)

end SemaevGeometry.StacksP1

namespace SemaevGeometry.StacksProduct

universe u

/-- The projective line as an object over the ground field. -/
abbrev coefficientLine (K : Type u) [Field K] :
    CategoryTheory.Over (AlgebraicGeometry.Spec (.of K)) :=
  CategoryTheory.Over.mk (StacksP1.projectiveLineOver K)

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksP1.h1Dual_surjective
#print axioms SemaevGeometry.StacksP1.exists_h1GridPair

#print axioms SemaevGeometry.StacksP1.h1BoundedDual_apply
#print axioms SemaevGeometry.StacksP1.h0Bounded

#print axioms SemaevGeometry.StacksP1.coeffScalar_eq
#print axioms SemaevGeometry.StacksP1.topTwist_isZero
#print axioms SemaevGeometry.StacksP1.nonnegTwist_isZero
