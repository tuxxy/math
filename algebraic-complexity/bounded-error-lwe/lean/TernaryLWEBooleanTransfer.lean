import SemaevCapped
import LWEImports

/-!
# Capped derivations under the Boolean error substitution

The substitution doubles degree. The three indicator identities supply
the bound on the images of the quadratic error axioms.
-/

namespace TernaryLWEBooleanTransfer

open MvPolynomial SemaevLastFall

theorem mem_cappedSpace_after_substitution
    {F σ τ : Type*} [Field F]
    {source : Set (MvPolynomial σ F)} {target : Set (MvPolynomial τ F)}
    {cap targetCap factor : ℕ}
    (φ : MvPolynomial σ F →ₐ[F] MvPolynomial τ F)
    (fits : factor * cap ≤ targetCap)
    (degree_bound : ∀ p, (φ p).totalDegree ≤ factor * p.totalDegree)
    (seeds : ∀ p ∈ source, p.totalDegree ≤ cap → φ p ∈ cappedSpace target targetCap)
    {p : MvPolynomial σ F} (hp : p ∈ cappedSpace source cap) :
    φ p ∈ cappedSpace target targetCap := by
  have transfer : cappedSpace source cap ≤
      (cappedSpace target targetCap).comap φ.toLinearMap := by
    apply cappedSpace_le
    · exact seeds
    · intro u g hg hcap
      change φ g ∈ cappedSpace target targetCap at hg
      change φ (u * g) ∈ cappedSpace target targetCap
      have hdegree := (degree_bound (u * g)).trans
        ((Nat.mul_le_mul_left factor hcap).trans fits)
      rw [map_mul] at hdegree ⊢
      exact mul_mem_cappedSpace hg hdegree
  exact transfer hp

section IndicatorIdentities

variable {R : Type*} [CommRing R]

theorem positive_indicator_identity (y : R) :
    (y ^ 2 + y) ^ 2 - 2 * (y ^ 2 + y) = (y + 2) * (y ^ 3 - y) := by
  ring

theorem negative_indicator_identity (y : R) :
    (y ^ 2 - y) ^ 2 - 2 * (y ^ 2 - y) = (y - 2) * (y ^ 3 - y) := by
  ring

theorem indicator_product_identity (y : R) :
    (y ^ 2 + y) * (y ^ 2 - y) = y * (y ^ 3 - y) := by
  ring

end IndicatorIdentities

end TernaryLWEBooleanTransfer
