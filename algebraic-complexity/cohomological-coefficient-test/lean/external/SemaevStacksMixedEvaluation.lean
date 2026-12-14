module

public import SemaevStacksMixedWeightedSection
public import SemaevStacksWeightedSection
public import SemaevStacksHomogeneousTwistTransport

/-! Evaluate the same homogeneous section that induces the coefficient map. -/

public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open SemaevGeometry.Abscissa SemaevGeometry.SchemeFibre SemaevGeometry.StacksP1 SemaevLastFall
open Stacks.AlgebraicGeometry.ProjPolyChart
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra strictModules

variable {K : Type u} [Field K]
variable {U V : Type u} {J : Type*} {n : ℕ}

private theorem weightedFoldTwist_eq (d : ℕ) :
    foldBox (pointProjectiveLine K) (fun _ : Fin n => pointTwist (K := K) d) =
      homogeneousProductTwist K n d :=
  congrArg (foldBox (pointProjectiveLine K)) (funext fun _ => pointTwist_eq_twistingSheaf d)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem weightedFoldSection_compare (e : U ⊕ V ≃ Fin n) (i : V) (d : ℕ)
    (s : Finset J) (c : J → K) (v : J → Fin n → ℕ) :
    (eqToHom (weightedFoldTwist_eq (K := K) (n := n) d)).app ⊤
      (weightedFoldSection (e (.inr i)) d s c v) =
    ((homogeneousProductTwist K n d).unitHomEquiv
      (mixedWeightedSection e d i s c (fun j a => Polynomial.X ^ v j a))).eval (op ⊤) := by
  have value := mixedWeightedSection_eval_top e d i s c (fun j a => Polynomial.X ^ v j a)
  change ((homogeneousProductTwist K n d).unitHomEquiv
    (mixedWeightedSection e d i s c (fun j a => Polynomial.X ^ v j a))).eval (op ⊤) = _ at value
  rw [weightedFoldSection, value, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let q := weightedAxisPolynomial (e (.inr i)) (c j) (v j)
  have eq := weightedAxisPolynomial_eq_update (e (.inr i)) (c j) (v j)
  rw [← eq]
  exact foldSection_degree_transport (n := n) (show d • (1 : ℕ) = d by simp)
    (fun a => (q a).homogenize d) _ _

private theorem pullbackGlobalSections_eqToHom_app_eq_zero_iff {X Y : Scheme.{u}}
    (f : X ⟶ Y) {L M : Y.Modules} (e : L = M) (s : Γ(L, ⊤)) :
    pullbackGlobalSections f M ((eqToHom e).app ⊤ s) = 0 ↔
      pullbackGlobalSections f L s = 0 := by
  subst M
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The multiplication section evaluates to its weighted monomials on the
coordinatewise projective abscissae. -/
theorem pullback_abscissaPower_mixedWeightedSection_eq_zero_iff
    [IsAlgClosed K] [DecidableEq K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (e : U ⊕ V ≃ Fin n) (i : V) (d : ℕ) (s : Finset J) (c : J → K)
    (v : J → Fin n → ℕ) (bounded : ∀ j ∈ s, ∀ a, v j a ≤ d)
    (P : (𝟙_ (Over (Spec (.of K)))) ⟶ power (curveOverBase W.a₄ W.a₆) n) :
    letI := weierstrassAbelianGrpObj W h₁ h₂ h₃
    let z (a : Fin n) := semaevProjectivePair (pointAbscissa ((weierstrassAbelianPointAddEquiv W h₁ h₂ h₃).symm
      (Additive.ofMul (P ≫ Pi.π (fun _ : Fin n => curveOverBase W.a₄ W.a₆) a))))
    let L := homogeneousProductTwist K n d
    let a := mixedWeightedSection e d i s c (fun j a => Polynomial.X ^ v j a)
    pullbackGlobalSections (P.left ≫ (abscissaPowerToFold W.a₄ W.a₆ n).left) L
      ((L.unitHomEquiv a).eval (op ⊤)) = 0 ↔
        ∑ j ∈ s, c j * ∏ a, (z a).1 ^ v j a * (z a).2 ^ (d - v j a) = 0 := by
  let := weierstrassAbelianGrpObj W h₁ h₂ h₃
  dsimp only
  rw [← weightedFoldSection_compare e i d s c v, pullbackGlobalSections_eqToHom_app_eq_zero_iff]
  exact pullback_abscissaPower_weightedFoldSection_eq_zero_iff W h₁ h₂ h₃ (e (.inr i)) d s c v bounded P

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.pullback_abscissaPower_mixedWeightedSection_eq_zero_iff
