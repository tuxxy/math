import SemaevCapped
import Mathlib.Tactic

/-!
# Degree and path budgets under restriction to a chain segment

The geometric specialization assigns outside auxiliary and original
coordinates to field constants. This file checks the proof-theoretic
replay. A multiplication by a killed variable turns into scalar
multiplication. All other multiplications retain their cap and auxiliary
path charges.
-/

namespace SemaevLocalizedReplay

section Metered

variable {F V J I : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The usual linear-and-coordinate derivation with a coordinatewise upper
bound on the weights along every input-to-output path. -/
inductive Metered (seeds : Set V) (legal : J → V → Prop)
    (act : J → V →ₗ[F] V) (weight : J → I → ℕ) : V → (I → ℕ) → Prop where
  | seed {p} : p ∈ seeds → Metered seeds legal act weight p 0
  | add {p q b} : Metered seeds legal act weight p b →
      Metered seeds legal act weight q b → Metered seeds legal act weight (p + q) b
  | smul (c : F) {p b} : Metered seeds legal act weight p b →
      Metered seeds legal act weight (c • p) b
  | mul (j : J) {p b} : legal j p → Metered seeds legal act weight p b →
      Metered seeds legal act weight (act j p) (b + weight j)
  | weaken {p a b} : a ≤ b → Metered seeds legal act weight p a →
      Metered seeds legal act weight p b

end Metered

section Replay

variable {F V W J K I : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- Replay of a metered derivation when every legal multiplier specializes
either to a legal metered multiplier or to a scalar. -/
theorem replay
    {seeds : Set V} {target : Set W}
    {legal : J → V → Prop} {legalTarget : K → W → Prop}
    {act : J → V →ₗ[F] V} {actTarget : K → W →ₗ[F] W}
    {weight : J → I → ℕ} {weightTarget : K → I → ℕ}
    (φ : V →ₗ[F] W)
    (hseed : ∀ p ∈ seeds, φ p ∈ target)
    (hstep : ∀ j p, legal j p →
      (∃ k, legalTarget k (φ p) ∧
        φ (act j p) = actTarget k (φ p) ∧ weightTarget k ≤ weight j) ∨
      (∃ c : F, φ (act j p) = c • φ p))
    {p b} (d : Metered seeds legal act weight p b) :
    Metered target legalTarget actTarget weightTarget (φ p) b := by
  induction d with
  | seed hp => exact Metered.seed (hseed _ hp)
  | add _ _ hp hq => simpa only [map_add] using Metered.add hp hq
  | smul c _ hp => simpa only [map_smul] using Metered.smul c hp
  | @mul j p b fits _ hp =>
      obtain ⟨k, hk, heq, hweight⟩ | ⟨c, heq⟩ := hstep j p fits
      · rw [heq]
        exact Metered.weaken (add_le_add_right hweight b) (Metered.mul k hk hp)
      · rw [heq]
        exact Metered.weaken (le_add_of_nonneg_right (fun i => Nat.zero_le _)) (Metered.smul c hp)
  | weaken h _ hp => exact Metered.weaken h hp

end Replay

section Polynomials

open MvPolynomial SemaevLastFall

variable {F σ τ I : Type*} [Field F]

/-- Replacing variables by variables or constants does not increase total
degree, even when different old variables are identified. -/
theorem totalDegree_specialization (φ : MvPolynomial σ F →ₐ[F] MvPolynomial τ F)
    (hcoord : ∀ i, (∃ j, φ (X i) = X j) ∨ (∃ c : F, φ (X i) = C c))
    (p : MvPolynomial σ F) : (φ p).totalDegree ≤ p.totalDegree := by
  have hx (i : σ) : (φ (X i)).totalDegree ≤ 1 := by
    obtain ⟨j, h⟩ | ⟨c, h⟩ := hcoord i <;> simp [h]
  have mono (m : σ →₀ ℕ) (c : F) :
      (φ (monomial m c)).totalDegree ≤ m.sum (fun _ n => n) := by
    rw [monomial_eq, map_mul, algHom_C, algebraMap_eq]
    simp only [Finsupp.prod, map_prod, map_pow]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_finsetProd _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hx i))
  have expand : φ p = ∑ m ∈ p.support, φ (monomial m (p.coeff m)) := by
    rw [← map_sum, support_sum_monomial_coeff]
  rw [expand]
  exact (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun m hm => (mono m _).trans (le_totalDegree hm))

/-- Constant specialization of the discarded coordinates preserves the
literal degree cap and the budgets of the retained coordinates. The map
may also rename retained coordinates. -/
theorem coordinate_specialization
    {sources : Set (MvPolynomial σ F)} {target : Set (MvPolynomial τ F)}
    {weight : σ → I → ℕ} {weightTarget : τ → I → ℕ} {cap : ℕ}
    (φ : MvPolynomial σ F →ₐ[F] MvPolynomial τ F)
    (hseed : ∀ p ∈ cappedSeeds sources cap, φ p ∈ cappedSeeds target cap)
    (hcoord : ∀ i, (∃ j, φ (X i) = X j ∧ weightTarget j ≤ weight i) ∨
      (∃ c : F, φ (X i) = C c))
    {p b} (d : Metered (cappedSeeds sources cap)
      (fun i q => (X i * q).totalDegree ≤ cap)
      (fun i => LinearMap.mulLeft F (X i)) weight p b) :
    Metered (cappedSeeds target cap)
      (fun i q => (X i * q).totalDegree ≤ cap)
      (fun i => LinearMap.mulLeft F (X i)) weightTarget (φ p) b := by
  apply replay φ.toLinearMap hseed _ d
  intro i q fits
  change ((X i) * q).totalDegree ≤ cap at fits
  have hvars i : (∃ j, φ (X i) = X j) ∨ (∃ c : F, φ (X i) = C c) :=
    (hcoord i).imp (fun ⟨j, h, _⟩ => ⟨j, h⟩) id
  have hfits := (totalDegree_specialization φ hvars ((X i) * q)).trans fits
  obtain ⟨j, hj, hw⟩ | ⟨c, hc⟩ := hcoord i
  · left
    refine ⟨j, ?_, ?_, hw⟩
    · change (X j * φ q).totalDegree ≤ cap
      simpa only [map_mul, hj] using hfits
    · change φ ((X i) * q) = (X j) * φ q
      rw [map_mul, hj]
  · right
    refine ⟨c, ?_⟩
    change φ ((X i) * q) = c • φ q
    rw [map_mul, hc, smul_eq_C_mul]

end Polynomials

end SemaevLocalizedReplay
