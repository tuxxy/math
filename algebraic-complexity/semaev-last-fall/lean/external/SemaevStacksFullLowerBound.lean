import SemaevAintlib
import SemaevRectangularDescent
import SemaevStacksPaperGeometry
import SemaevStacksCurveOriginDegree
import SemaevStacksAbscissaPicard
import SemaevStacksProjectiveTwistPicard
import StacksFrontier.AlgebraicGeometry.Cube.TheoremOfTheCube

/-! The lower bound for the prime-field shared-grid and independent target draw. -/

noncomputable section

namespace SemaevLastFall

open SemaevGeometry.Abscissa SemaevGeometry.StacksProduct

/-- The bounded-density lower bound for the original joint law. -/
theorem paperSemaevLowerBound_failure_le_prime {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve.Affine (ZMod p)) [W.IsElliptic] {m C : ℕ} (large : 96 ≤ m + 2) (hC : C ≤ m + 2)
    (density : paperGridSize (m + 2) ^ (m + 2) ≤ C * (m + 2).factorial * p)
    (short₁ : W.a₁ = 0) (short₂ : W.a₂ = 0) (short₃ : W.a₃ = 0)
    (odd : Odd (Nat.card W.Point)) :
    uniformProbability (fun draw : UnorderedSample (ZMod p) (paperGridSize (m + 2)) =>
      lastFallDegree (sharedGridSystem draw.2.val (recursiveSemaevAt (m + 1) W draw.1)) <
        paperLowerCap (m + 2)) ≤ (2 + 12 * (C : ℚ)) / ((m + 2 : ℕ) : ℚ) ^ 3 := by
  classical
  obtain ⟨_, _, fieldSize, _⟩ := paperDensityGuards p (m+2) C (by omega) hC density
  have positive : 0 < (m+2)^2 := pow_pos (by omega) 2
  have hp : 2 < p := by omega
  have two : (2 : ZMod p) ≠ 0 := fun zero =>
    (not_le_of_gt hp) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp zero))
  let K := AlgebraicClosure (ZMod p)
  let WK := W.map (algebraMap (ZMod p) K)
  let _ : WK.IsElliptic := inferInstance
  have h₁ : WK.a₁ = 0 := by simp [WK, short₁]
  have h₂ : WK.a₂ = 0 := by simp [WK, short₂]
  have h₃ : WK.a₃ = 0 := by simp [WK, short₃]
  let _ := weierstrassAbelianGrpObj WK h₁ h₂ h₃
  let _ := weierstrassAbelian_isAbelianVariety WK h₁ h₂ h₃
  let E := curveOverBase WK.a₄ WK.a₆
  have dim := curveOverBase_topologicalKrullDim_le_one WK.a₄ WK.a₆
  have extended : PaperRectangularInjectivity WK (m+1) :=
    paperRectangularInjectivity_of_originGeometry two WK h₁ h₂ h₃
      (Stacks.Groupoids.hasTheoremOfTheCube K E) dim
      (weierstrassAbelian_origin_degree_one WK h₁ h₂ h₃ dim)
      (weierstrass_abscissa_pullbackPicardClass_twistingSheaf_one WK h₁ h₂ h₃
        (SemaevGeometry.StacksProjectiveTwist.isInvertible_twistingSheaf K 1 1))
      (m+1) (by omega)
  exact paperSemaevLowerBound_failure_le_prime_of_rectangularInjectivity W large hC density
    short₁ short₂ short₃ odd (paperRectangularInjectivity_descend_algebraicClosure W (m+1) extended)

end SemaevLastFall

#print axioms SemaevLastFall.paperSemaevLowerBound_failure_le_prime
