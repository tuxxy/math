import RankTest

/-! Probability reduction. The bound on rank defects is explicitly a
hypothesis in the final corollary. It is the missing estimate. -/
namespace TernaryLWE.Extension
open Filter MvPolynomial
open scoped Classical
noncomputable section

variable {q n m : ℕ} [Fact (Nat.Prime q)]

def badRank (k : ℕ) (A : Fin m → Fin n → ZMod q) : Prop :=
  ∃ (H : Family (Fin n)), H.card ≤ n^k ∧ (∀ U ∈ H, U.card = k+3) ∧
    ∃ (b : Fin m → ZMod q) (x : Fin n → ZMod q), (∀ i, x i ≠ 0) ∧
      ∃ (j : ℕ), 0 < j ∧ j ≤ k ∧ RankDefect (survives H (k+3) (radius n k)) A b x j

theorem badRank_of_short {A : Fin m → Fin n → ZMod q} {k : ℕ}
    (good : Forces k A) (proof : PolyProof k A) : badRank k A := by
  obtain ⟨b,rows,p,valid,mem,ne,le,cheap⟩ := proof
  obtain ⟨H,bd,all,th,x,hx,j,pos,hj,c,h,_⟩ := good.script valid cheap mem ne le
  exact ⟨H,bd,all,b,x,hx,j,pos,hj,(defect_iff th).mpr ⟨c,h⟩⟩

theorem rank_reduction {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) (k a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (PolyProof (n:=n) (q:=q n) (m:=m n) k) ≤
        Fintype.card (Fin (m n) → Fin n → ZMod (q n)) +
        n^a * count (badRank (n:=n) (q:=q n) (m:=m n) k) := by
  filter_upwards [force_law hκ q m law samples k a] with n est
  have split : count (PolyProof (n:=n) (q:=q n) (m:=m n) k) ≤
      count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬Forces k A) +
      count (badRank (n:=n) (q:=q n) (m:=m n) k) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases h : Forces k A
    · by_cases proof : PolyProof k A
      · simp [proof,badRank_of_short h proof]
      simp [proof]
    simp [h]; split_ifs <;> omega
  apply (Nat.mul_le_mul_left _ split).trans
  rw [mul_add]
  exact Nat.add_le_add_right est _

/-- Conditional only. The hypothesis ranges over all allowed
forbidden sets, not just a fixed set independent of the matrix. -/
theorem gap_if_rank_rare {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) (k a : ℕ)
    (rare : ∀ᶠ n in atTop, n^(a+1) * count (badRank (n:=n) (q:=q n) (m:=gapSamples n) k) ≤
      Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n))) :
    ∀ᶠ n in atTop,
      n^a * count (PolyProof (n:=n) (q:=q n) (m:=gapSamples n) k) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) := by
  filter_upwards [rank_reduction hκ q gapSamples law gap_law k (a+1),rare,
    eventually_ge_atTop 2] with n first second hn
  have joint := first.trans (Nat.add_le_add_left second _)
  rw [← two_mul, pow_succ,mul_comm (n^a),mul_assoc] at joint
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact (Nat.mul_le_mul_right _ hn).trans joint

end
end TernaryLWE.Extension
