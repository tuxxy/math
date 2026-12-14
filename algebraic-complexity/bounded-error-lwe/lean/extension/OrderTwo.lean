import CleanBarrier

/-! A barrier to the complete-set method. It is not a rank defect on
the family of all surviving tests. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable {n k t : ℕ}

lemma gap_dim (ht : 32 ≤ t) : (4*t^5)^3 < gapSamples (t^6) := by
  apply Nat.le_floor
  have gt : 1 < (t:ℝ) := by exact_mod_cast (show 1 < t by omega)
  have big : (32:ℝ) ≤ t := by exact_mod_cast ht
  have tp : 0 < (t:ℝ) := by linarith
  push_cast
  rw [Real.log_pow]
  push_cast
  rw [le_div_iff₀ (by have := Real.log_pos gt; positivity)]
  have scale : (1:ℝ) ≤ (t:ℝ)^15 := one_le_pow₀ gt.le
  calc
    _ ≤ (65*(t:ℝ)^15)*(6*t) := by
      gcongr
      · nlinarith only [scale]
      exact (Real.log_le_sub_one_of_pos tp).trans (by linarith)
    _ = (390:ℝ)*(t:ℝ)^16 := by ring
    _ ≤ (t:ℝ)^2*(t:ℝ)^16 := by gcongr; nlinarith
    _ = _ := by ring

def cubicTest {m : ℕ} (A : Fin m → Fin n → F) (S : Finset (Fin n)) (c : Fin m → F)
    (u : ↥S × ↥S × ↥S) : F := entry A c u.1.val u.2.1.val u.2.2.val

lemma cubic_not_inj [Fintype F] {m : ℕ} (A : Fin m → Fin n → F)
    (S : Finset (Fin n)) (small : S.card^3 < m) : ¬Function.Injective (cubicTest A S) := by
  intro inj
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_prod,Fintype.card_coe,show S.card*(S.card*S.card) = S.card^3 by ring] at le
  exact (Nat.pow_lt_pow_right Fintype.one_lt_card small).not_ge le

/-- For every fixed k at least two there are arbitrarily large
dimensions where no completely live restriction can even distinguish
all cubic combinations using the full ordered tensor with repetitions. -/
theorem order_two_barrier (hk : 2 ≤ k) (ht : 32 ≤ t) (hn : 2*(k+5) ≤ t^6) :
    ∃ H : Family (Fin (t^6)), H.card ≤ (t^6)^k ∧ (∀ U ∈ H, U.card = k+3) ∧
      ∀ S : Finset (Fin (t^6)),
        (∀ V ⊆ S, V.card = 5 → survives H (k+3) (radius (t^6) k) V) →
        S.card^3 < gapSamples (t^6) ∧
        ∀ (q : ℕ) [Fact (Nat.Prime q)] (A : Fin (gapSamples (t^6)) → Fin (t^6) → ZMod q),
          ¬Function.Injective (cubicTest A S) := by
  obtain ⟨D,cost,len,small⟩ := blocks ht
  obtain ⟨H,bd,all,kill⟩ := mark_supersets hk hn cost len
  refine ⟨H,bd,all,?_⟩
  intro S live
  have size := small S (fun U hu sub => kill U hu (live U sub (len _ hu)))
  have lt := (Nat.pow_le_pow_left size 3).trans_lt (gap_dim ht)
  exact ⟨lt,fun _ _ A => cubic_not_inj A S lt⟩

open Filter

/-- Conditional only. No probability hypothesis on first-order
defects remains. The other orders still require a new estimate. -/
theorem gap_if_higher_rare {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) {k : ℕ} (hk : 0 < k) (a : ℕ)
    (rare : ∀ᶠ n in atTop, n^(a+1) * count (Higher (n:=n) (q:=q n) (m:=gapSamples n) k) ≤
      Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n))) :
    ∀ᶠ n in atTop,
      n^a * count (PolyProof (n:=n) (q:=q n) (m:=gapSamples n) k) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) := by
  filter_upwards [reduce_higher hκ q gapSamples law gap_law hk (a+1),rare,
    eventually_ge_atTop 2] with n first second hn
  have joint := first.trans (Nat.add_le_add_left second _)
  rw [← two_mul, pow_succ,mul_comm (n^a),mul_assoc] at joint
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact (Nat.mul_le_mul_right _ hn).trans joint

end
end TernaryLWE.Extension.First
