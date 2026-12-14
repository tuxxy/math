import TernaryLWEInternal
import TernaryLWESampling
import TernaryLWESolutions

/-! The two finite conclusions on a common event. All randomness in this
statement is uniform over the original matrix. The two rank estimates in this reduction are
discharged by uniform_rank in TernaryLWEFinite. -/
namespace TernaryLWE
open MvPolynomial SemaevLastFall TernaryLWEFilteredClosure
noncomputable section
open scoped Classical

variable {F σ ι : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

structure Bounds (A : ι → σ → F) (D : ℕ) : Prop where
  direct : ∀ b d, d ≤ D → cappedSpace (system A b) d = directSpan (system A b) d
  exclude : ∀ d, d ≤ D → Hard (system A) d
  expanded : ∀ b rows p, Proof (system A b) rows p → p ≠ 0 → p.totalDegree ≤ 2 →
    2 ^ ((D+1)/2-3) ≤ (large ((D+1)/2) rows).card ∧ 2 ^ ((D+1)/2-3) ≤ size rows
  refute : ∀ b, (∀ x, ¬solves A b x) →
    1 ∈ Ideal.span (system A b) ∧ 1 ∉ cappedSpace (system A b) D ∧
      D < lastFallDegree (system A b)
  recover : ∀ s e, (∀ i, e i ∈ ternary F) → ∀ j, let b := offsets A s e
    solves A b s ∧ (∀ x, solves A b x → x = s) ∧
      X j - C (s j) ∈ Ideal.span (system A b) ∧
      X j - C (s j) ∉ cappedSpace (system A b) D ∧ D < lastFallDegree (system A b)

theorem bounds_of_good (A : ι → σ → F) {D t : ℕ}
    (hq : Fintype.card F = 2*t+3) (hd : 3 ≤ D)
    (exactness : ExactThrough A t D) (long : ¬Short ((D+1)/2) A) (clean : ¬Collision A) :
    Bounds A D := by
  have hard := degree_exclusion A hq hd exactness
  refine ⟨fun b _ h => capped_eq_direct A b hq hd exactness h, ?_,
    proof_size_of_good long, fun b => unsat A b D hd hard, ?_⟩
  · intro d h b p hp
    exact hard b p (cappedSpace_mono _ h hp)
  · intro s e he j
    have hu := unique_planted A clean s e he
    exact ⟨planted_solves _ _ _ he, hu, planted A _ s j D hd hard hu⟩

theorem bad_count (D t : ℕ) (hq : Fintype.card F = 2*t+3) (hd : 3 ≤ D) :
    count (fun A : ι → σ → F => ¬Bounds A D) ≤
      count (fun A : ι → σ → F => ¬ExactThrough A t D) +
      count (Short (σ := σ) (ι := ι) (F := F) ((D+1)/2)) +
      count (Collision (σ := σ) (ι := ι) (F := F)) := by
  simp only [count_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  by_cases e : ExactThrough A t D
  · by_cases s : Short ((D+1)/2) A
    · simp [s]; split_ifs <;> omega
    by_cases c : Collision A
    · simp [c]; split_ifs <;> omega
    simp [bounds_of_good A hq hd e s c]
  simp [e]; split_ifs <;> omega

/-- With rank failure at most u/v in both sample laws, failure of either
conclusion has probability at most 33 u/v + (q^n-1) (5/q)^m. Denominators
are cleared, so the estimate uses exact counts only. -/
theorem degree_and_size
    (hF : (ternary F).card = 3) (hn : 64 ≤ Fintype.card σ)
    (D t u v : ℕ) (hq : Fintype.card F = 2*t+3)
    (hd : 5 ≤ D) (fits : (D+1)/2 ≤ Fintype.card σ)
    (original : v * count (fun A : ι → σ → F => ¬ExactThrough A t D) ≤
      u * Fintype.card (ι → σ → F))
    (restricted : ∀ (τ : Type) [Fintype τ] [DecidableEq τ],
      Fintype.card σ / 4 ≤ Fintype.card τ → Fintype.card τ ≤ Fintype.card σ →
      v * count (fun A : τ ⊕ ι → τ → F => ¬ExactThrough A t D) ≤
        u * Fintype.card (τ ⊕ ι → τ → F)) :
    let q := Fintype.card F
    let m := Fintype.card ι
    let n := Fintype.card σ
    v * count (fun A : ι → σ → F => ¬Bounds A D) * q^m ≤
      (33 * u * q^m + v * (q^n - 1) * 5^m) * Fintype.card (ι → σ → F) := by
  dsimp only
  have sizeBad := size_of_exactness_count hF hn D t u v hq hd fits restricted
  have col := collision_count (F := F) (σ := σ) (ι := ι)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left v
    (bad_count (σ := σ) (ι := ι) D t hq (by omega)))).trans
  rw [Nat.mul_add, Nat.mul_add v, Nat.add_mul, Nat.add_mul, mul_assoc v (count Collision)]
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ original)
    (Nat.mul_le_mul_right _ sizeBad)) (Nat.mul_le_mul_left v col)).trans
  exact le_of_eq (by ring)

end
end TernaryLWE
