module

public import SemaevStacksCurveGeometry
public import SemaevWeierstrassGroup
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety

/-!
# The concrete short Weierstrass model as an abelian variety

Over an algebraically closed field, the proper, geometrically integral curve
with the shifted secant group law satisfies the abelian-variety hypotheses.
-/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)

local notation "E" => curveOverBase W.a₄ W.a₆

attribute [local instance] gluedCurveStructure_isProper gluedCurveStructure_geometricallyIntegral
  gluedCurveStructure_flat gluedCurveStructure_universallyOpen

/-- The internal group with the checked short Weierstrass point law. -/
@[expose, instance_reducible]
noncomputable def weierstrassAbelianGrpObj : GrpObj E :=
  weierstrassGrpObjOfGeometry W short₁ short₂ short₃

theorem weierstrassAbelian_isComm :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    IsCommMonObj E :=
  weierstrassGrpObjOfGeometry_isComm W short₁ short₂ short₃

/-- The actual group scheme satisfies the abelian variety class used by the cube theorem. -/
theorem weierstrassAbelian_stacksIsAbelianVariety :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    Stacks.Groupoids.IsAbelianVariety K E :=
  @gluedCurve_isAbelianVariety K _ _ W.a₄ W.a₆ (weierstrassAbelianGrpObj W short₁ short₂ short₃)

/-- The same geometry gives the abelian variety class used for Picard computations. -/
theorem weierstrassAbelian_isAbelianVariety :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    AlgebraicGeometry.IsAbelianVariety K E := by
  let := weierstrassAbelianGrpObj W short₁ short₂ short₃
  let := weierstrassAbelian_stacksIsAbelianVariety W short₁ short₂ short₃
  exact .mk

/-- Identify the group of rational points with the Weierstrass group used in the source. -/
noncomputable def weierstrassAbelianPointAddEquiv :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    W.Point ≃+ Additive ((𝟙_ (Over (Spec (CommRingCat.of K)))) ⟶ E) :=
  weierstrassPointAddEquivOfGeometry W short₁ short₂ short₃

theorem weierstrassAbelianPointAddEquiv_apply (P : W.Point) :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    weierstrassAbelianPointAddEquiv W short₁ short₂ short₃ P =
      Additive.ofMul (weierstrassOverPointEquiv W short₁ short₂ short₃ P) :=
  weierstrassPointAddEquivOfGeometry_apply W short₁ short₂ short₃ P

/-- The additive point identification gives the abscissa of each point of the
concrete abelian variety, including the origin at infinity. -/
theorem weierstrassAbelianPointAddEquiv_abscissa (P : W.Point) :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    (Additive.toMul (weierstrassAbelianPointAddEquiv W short₁ short₂ short₃ P)).left ≫
      abscissaProjection W.a₄ W.a₆ = lineRationalPoint ((W.pointEquiv P : Option _).map (fun p => p.val.1)) := by
  rw [weierstrassAbelianPointAddEquiv_apply]
  change (weierstrassOverPointEquiv W short₁ short₂ short₃ P).left ≫
    abscissaProjection W.a₄ W.a₆ = _
  rw [weierstrassOverPointEquiv_left]
  exact weierstrassRationalPointEquiv_abscissa W short₁ short₂ short₃ P

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.weierstrassAbelian_isAbelianVariety
#print axioms SemaevGeometry.Abscissa.weierstrassAbelian_stacksIsAbelianVariety
#print axioms SemaevGeometry.Abscissa.weierstrassAbelianPointAddEquiv
