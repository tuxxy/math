module

public import SemaevStacksFoldFibreEvaluation
public import SemaevStacksHomogeneousEvaluation
public import SemaevStacksProjectivePowerPoint

/-! The projective section of a sparse polynomial and its evaluation at rational points. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open SemaevGeometry.Abscissa SemaevGeometry.SchemeFibre SemaevLastFall
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

variable {K : Type u} [Field K]

local notation "Ground" => Spec (CommRingCat.of K)
local notation "GroundPoint" => Over.mk (𝟙 Ground)
local notation:100 "Sec" F:arg => (fibreSections (K := K) F)

open SemaevGeometry.StacksP1 (homogenizedPointSection pointTwist pointTwist_isQuasicoherent
  pointSectionScalar pointSectionScalar_homogenized normalizedPointChart normalizedPointCoordinates
  normalizedPointCoordinates_apply_chart pointChartMorphism)

/-- The section associated to a sparse list of homogeneous monomials. -/
@[expose]
def weightedFoldSection {n : ℕ} (axis : Fin n) (d : ℕ) {I : Type*} (s : Finset I)
    (c : I → K) (e : I → Fin n → ℕ) :
    Γ(foldBox (pointProjectiveLine K) (fun _ : Fin n => pointTwist (K := K) d), ⊤) :=
  ∑ a ∈ s, foldSection (pointProjectiveLine K) (fun _ : Fin n => pointTwist (K := K) d)
    (fun i => homogenizedPointSection d (weightedAxisPolynomial axis (c a) (e a) i))

private def pointScalarOfEq (d : ℕ) (x : Option K)
    {p : Ground ⟶ (pointProjectiveLine K).left}
    (hp : p = pointChartMorphism (normalizedPointChart x) (normalizedPointCoordinates x)) :
    Sec ((Scheme.Modules.pullback p).obj (pointTwist (K := K) d)) ≃ₗ[K] K :=
  hp.symm ▸ pointSectionScalar (normalizedPointChart x) (normalizedPointCoordinates x) d

set_option maxRecDepth 4096 in
private theorem pointScalarOfEq_homogenized (d : ℕ) (x : Option K)
    {p : Ground ⟶ (pointProjectiveLine K).left}
    (hp : p = pointChartMorphism (normalizedPointChart x) (normalizedPointCoordinates x))
    (q : Polynomial K) :
    pointScalarOfEq d x hp (pullbackGlobalSections p (pointTwist (K := K) d) (homogenizedPointSection d q)) =
      MvPolynomial.eval (normalizedPointCoordinates x) (q.homogenize d) := by
  subst p
  exact pointSectionScalar_homogenized _ _ (normalizedPointCoordinates_apply_chart x) d q

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem pullback_weightedFoldSection_eq_zero_iff {n : ℕ} (axis : Fin n) (d : ℕ)
    {I : Type*} (s : Finset I) (c : I → K) (e : I → Fin n → ℕ) (bounded : ∀ a ∈ s, ∀ i, e a i ≤ d)
    (P : GroundPoint ⟶ foldProduct (pointProjectiveLine K) n)
    (z : Fin n → Option K)
    (normalized : ∀ i, P.left ≫ foldProjection (pointProjectiveLine K) i =
      pointChartMorphism (normalizedPointChart (z i)) (normalizedPointCoordinates (z i))) :
    pullbackGlobalSections P.left _ (weightedFoldSection axis d s c e) = 0 ↔
      ∑ a ∈ s, c a * (∏ i, (semaevProjectivePair (z i)).1 ^ e a i *
        (semaevProjectivePair (z i)).2 ^ (d - e a i)) = 0 := by
  let X := pointProjectiveLine K
  let j (i : Fin n) : GroundPoint ⟶ X :=
    Over.homMk (P.left ≫ foldProjection X i) (by
      rw [Category.assoc, foldProjection_over]
      exact Over.w P)
  have P_eq : P = foldRationalPoint X j :=
    foldRationalPoint_ext X (fun i => (foldRationalPoint_projection X j i).symm)
  rw [P_eq]
  let F (_ : Fin n) := pointTwist (K := K) d
  let hF (_ : Fin n) := pointTwist_isQuasicoherent (K := K) d
  let v (i : Fin n) := pointScalarOfEq d (z i) (normalized i)
  let ε := foldFibreScalar X F hF j v
  have H : ε (pullbackGlobalSections (foldRationalPoint X j).left _ (weightedFoldSection axis d s c e)) =
      ∑ a ∈ s, c a * (∏ i, (semaevProjectivePair (z i)).1 ^ e a i *
        (semaevProjectivePair (z i)).2 ^ (d - e a i)) := by
    rw [weightedFoldSection, foldFibreScalar_sum_pure]
    apply Finset.sum_congr rfl
    intro a ha
    calc
      _ = ∏ i, MvPolynomial.eval (normalizedPointCoordinates (z i))
          ((weightedAxisPolynomial axis (c a) (e a) i).homogenize d) := by
        apply Finset.prod_congr rfl
        intro i _
        exact pointScalarOfEq_homogenized d (z i) (p := (j i).left) (normalized i) _
      _ = _ := prod_weightedAxisPolynomial_eq_homogeneousWeight axis (c a) (e a) d
        (fun i => semaevProjectivePair (z i)) (bounded a ha)
  constructor
  · intro h
    rw [h, map_zero] at H
    exact H.symm
  · intro h
    apply ε.injective
    rw [H, h, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the actual curve product uses its normalized projective abscissae. -/
theorem pullback_abscissaPower_weightedFoldSection_eq_zero_iff [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {n : ℕ} (axis : Fin n) (d : ℕ) {I : Type*} (s : Finset I)
    (c : I → K) (e : I → Fin n → ℕ) (bounded : ∀ a ∈ s, ∀ i, e a i ≤ d)
    (P : (𝟙_ (Over (Spec (.of K)))) ⟶ power (curveOverBase W.a₄ W.a₆) n) :
    letI := weierstrassAbelianGrpObj W h₁ h₂ h₃
    let xs (i : Fin n) := pointAbscissa ((weierstrassAbelianPointAddEquiv W h₁ h₂ h₃).symm
      (Additive.ofMul (P ≫ Pi.π (fun _ : Fin n => curveOverBase W.a₄ W.a₆) i)))
    pullbackGlobalSections (P.left ≫ (abscissaPowerToFold W.a₄ W.a₆ n).left) _
      (weightedFoldSection axis d s c e) = 0 ↔
        ∑ a ∈ s, c a * (∏ i, (semaevProjectivePair (xs i)).1 ^ e a i *
          (semaevProjectivePair (xs i)).2 ^ (d - e a i)) = 0 := by
  dsimp only
  let _ : GrpObj (curveOverBase W.a₄ W.a₆) := weierstrassAbelianGrpObj W h₁ h₂ h₃
  let xs (i : Fin n) := pointAbscissa ((weierstrassAbelianPointAddEquiv W h₁ h₂ h₃).symm
    (Additive.ofMul (P ≫ Pi.π (fun _ : Fin n => curveOverBase W.a₄ W.a₆) i)))
  have eval := pullback_weightedFoldSection_eq_zero_iff axis d s c e bounded
    (P ≫ abscissaPowerToFold W.a₄ W.a₆ n) xs (fun i => by
      rw [Over.comp_left, Category.assoc]
      exact projectivePowerPoint_eq_normalizedPointChart W h₁ h₂ h₃ P i)
  rw [Over.comp_left] at eval
  exact eval

set_option backward.isDefEq.respectTransparency false in
/-- The section formed from the full sparse support evaluates as the multihomogenization. -/
theorem pullback_abscissaPower_polynomial_eq_zero_iff [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {n : ℕ} (axis : Fin n) (d : ℕ) (p : MvPolynomial (Fin n) K)
    (bounded : ∀ i, p.degreeOf i ≤ d)
    (P : (𝟙_ (Over (Spec (.of K)))) ⟶ power (curveOverBase W.a₄ W.a₆) n) :
    letI := weierstrassAbelianGrpObj W h₁ h₂ h₃
    let z (i : Fin n) := semaevProjectivePair
      (pointAbscissa ((weierstrassAbelianPointAddEquiv W h₁ h₂ h₃).symm
        (Additive.ofMul (P ≫ Pi.π (fun _ : Fin n => curveOverBase W.a₄ W.a₆) i))))
    pullbackGlobalSections (P.left ≫ (abscissaPowerToFold W.a₄ W.a₆ n).left) _
      (weightedFoldSection axis d p.support p.coeff (fun a i => a i)) = 0 ↔
        MvPolynomial.eval (Sum.elim (fun i => (z i).1) (fun i => (z i).2))
          (multihomogenize d p) = 0 := by
  dsimp only
  rw [eval_multihomogenize, homogeneousEval_sum]
  exact pullback_abscissaPower_weightedFoldSection_eq_zero_iff W h₁ h₂ h₃ axis d p.support p.coeff
    (fun a i => a i) (fun a ha i => (MvPolynomial.le_degreeOf_of_mem_support i ha).trans (bounded i)) P

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.pullback_weightedFoldSection_eq_zero_iff
#print axioms SemaevGeometry.StacksProduct.pullback_abscissaPower_weightedFoldSection_eq_zero_iff
#print axioms SemaevGeometry.StacksProduct.pullback_abscissaPower_polynomial_eq_zero_iff
