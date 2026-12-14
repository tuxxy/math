module

public import SemaevStacksWeierstrassGroup
public import SemaevStacksCurveOriginLocal

/-! The identity divisor used in the signed-fibre argument is the computed
Cartier origin of the concrete short Weierstrass model. -/

public section

namespace SemaevGeometry.Abscissa

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)

local notation "E" => curveOverBase W.a₄ W.a₆
local notation "FieldPoint" => 𝟙_ (Over (Spec (CommRingCat.of K)))

attribute [local instance] gluedCurveStructure_isProper gluedCurveStructure_geometricallyIntegral
  gluedCurveStructure_flat gluedCurveStructure_universallyOpen

/-- Identify the group identity on the scheme with the curve's origin chart. -/
theorem weierstrassAbelian_one_left :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    (1 : FieldPoint ⟶ E).left = originRationalPoint W.a₄ W.a₆ :=
  weierstrassGrpObjOfGeometry_one_left W short₁ short₂ short₃

/-- The identity on the concrete abelian variety is a closed immersion. -/
theorem weierstrassAbelian_one_isClosedImmersion :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    IsClosedImmersion (1 : FieldPoint ⟶ E).left := by
  rw [weierstrassAbelian_one_left W short₁ short₂ short₃]
  exact originRationalPoint_isClosedImmersion W.a₄ W.a₆

/-- The ideal of the group identity is the effective Cartier ideal computed
in the origin chart. -/
theorem weierstrassAbelian_one_isEffectiveCartier :
    letI := weierstrassAbelianGrpObj W short₁ short₂ short₃
    Stacks.Divisors.IsEffectiveCartierDivisor (1 : FieldPoint ⟶ E).left.ker := by
  rw [weierstrassAbelian_one_left W short₁ short₂ short₃]
  exact originIdeal_isEffectiveCartier W.a₄ W.a₆

end SemaevGeometry.Abscissa

#print axioms SemaevGeometry.Abscissa.weierstrassAbelian_one_isClosedImmersion
#print axioms SemaevGeometry.Abscissa.weierstrassAbelian_one_isEffectiveCartier
