module

public import SemaevStacksProjectivePoint
public import SemaevStacksInfinityFibre
public import SemaevStacksPowerFold

/-! The product abscissa map at rational points, in the normalized factor charts. -/

@[expose] public noncomputable section

namespace SemaevGeometry.StacksProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SemaevGeometry.Abscissa SemaevGeometry.SchemeFibre SemaevGeometry.StacksP1 SemaevLastFall
open scoped MonoidalCategory CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K]

/-- The projective line whose chart model is used for the coefficient test. -/
abbrev pointProjectiveLine (K : Type u) [Field K] : Over (Spec (.of K)) :=
  Over.mk (projectiveLineStructure K)

/-- The coordinatewise abscissa map, with the target written as an iterated product. -/
def abscissaPowerToFold (a b : K) (n : ℕ) :
    power (curveOverBase a b) n ⟶ foldProduct (pointProjectiveLine K) n :=
  CategoryTheory.Limits.Pi.map (fun _ : Fin n => abscissaProjectiveOver a b) ≫
    (powerIsoFold (pointProjectiveLine K) n).hom

set_option backward.isDefEq.respectTransparency false in
/-- Each point of the curve power gives the normalized homogeneous coordinates of its
abscissa on the corresponding projective factor. -/
theorem projectivePowerPoint_eq_normalizedPointChart [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    {n : ℕ} (P : (𝟙_ (Over (Spec (.of K)))) ⟶ power (curveOverBase W.a₄ W.a₆) n) (i : Fin n) :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    let C := curveOverBase W.a₄ W.a₆
    let p := (weierstrassAbelianPointAddEquiv W short₁ short₂ short₃).symm
      (Additive.ofMul (P ≫ Pi.π (fun _ : Fin n => C) i))
    let x := pointAbscissa p
    P.left ≫ (abscissaPowerToFold W.a₄ W.a₆ n).left ≫ foldProjection (pointProjectiveLine K) i =
      pointChartMorphism (normalizedPointChart x) (normalizedPointCoordinates x) := by
  dsimp only
  let C := curveOverBase W.a₄ W.a₆
  let X := pointProjectiveLine K
  let v := abscissaProjectiveOver W.a₄ W.a₆
  let p := P ≫ Pi.π (fun _ : Fin n => C) i
  have h : P ≫ CategoryTheory.Limits.Pi.map (fun _ : Fin n => v) ≫ Pi.π (fun _ : Fin n => X) i = p ≫ v := by
    rw [Pi.map_π, Category.assoc]
  have hg := congrArg (fun j : (𝟙_ (Over (Spec (.of K)))) ⟶ X => j.left) h
  simp only [Over.comp_left] at hg
  rw [abscissaPowerToFold, Over.comp_left, Category.assoc, powerIsoFold_left_projection, hg]
  exact projectiveAbscissa_eq_normalizedPointChart W short₁ short₂ short₃ p

end SemaevGeometry.StacksProduct

#print axioms SemaevGeometry.StacksProduct.projectivePowerPoint_eq_normalizedPointChart
