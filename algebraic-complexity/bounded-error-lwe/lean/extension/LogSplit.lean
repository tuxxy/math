import RankSpread

/-! At the logarithmic sample count, nonzero cancellation must
occur on at least a constant times n³ log n six-sets. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}


open Filter
variable {n q C : ℕ} [Fact (Nat.Prime q)]

def LogSplit (C : ℕ) (A : Fin (gapSamples n) → Fin n → ZMod q) :=
  ∃ c : Table (Fin n) (Fin (gapSamples n)) (ZMod q),
    (∀ T, c T ≠ 0 → T.card = 3) ∧ (exceptions A c).card ≤ C*n^2 ∧
      n^3 * ⌊Real.log n⌋₊ ≤ (4096000*655360000)*(splitSets A c).card

lemma log_cost (hn : 200 ≤ n) :
    gapSamples n * (⌊Real.log n⌋₊ / 4096000) * 4096000 ≤ n^3 ∧ ⌊Real.log n⌋₊ ≤ n := by
  have big : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have lg := Real.log_pos big
  have le : (gapSamples n : ℝ) ≤ (n:ℝ)^3/Real.log n := Nat.floor_le (by positivity)
  have lf := Nat.floor_le lg.le
  constructor
  · have h := (mul_le_mul_of_nonneg_left lf (Nat.cast_nonneg (gapSamples n))).trans
      ((le_div_iff₀ lg).mp le)
    have h' : gapSamples n * ⌊Real.log n⌋₊ ≤ n^3 := by exact_mod_cast h
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans h'
  have h := lf.trans ((Real.log_le_sub_one_of_pos (zero_lt_one.trans big)).trans
    (sub_le_self _ (by norm_num)))
  exact_mod_cast h

theorem log_of_imbalance {A : Fin (gapSamples n) → Fin n → ZMod q}
    (hn : 200 ≤ n) (large : 131072000*C ≤ n) (hq : 25 ≤ q)
    (good : twoBlocks A) (bad : Imbalance C A) : LogSplit C A := by
  obtain ⟨c,layer,few,spread⟩ := bad
  refine ⟨c,layer,few,?_⟩
  have six : (6 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 6).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  have two : (2 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 2).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  let t := ⌊Real.log n⌋₊ / 4096000
  let u := cap n / 2
  have big := Nat.pow_le_pow_left hn 3
  have bd := cap_size (by omega : 32 ≤ n)
  have room : n^3 ≤ 4096000*u := by unfold u; omega
  obtain ⟨cost,logle⟩ := log_cost hn
  have price : gapSamples n*t ≤ u := by unfold t; omega
  have sparse := Nat.mul_le_mul_right (n^2) large
  rw [mul_assoc,← pow_succ' n 2] at sparse
  change 131072000*(C*n^2) ≤ n^3 at sparse
  have tiny : (exceptions A c).card ≤ (splitSets A c).card := by omega
  have fit : (exceptions A c).card + t*n^2 ≤ u := by
    have tc : 4096000*(C+t) ≤ 2*n := by unfold t; omega
    have e := Nat.mul_le_mul_right (n^2) tc
    rw [mul_assoc,mul_assoc,← pow_succ' n 2,add_mul] at e
    change 4096000*(C*n^2+t*n^2) ≤ 2*n^3 at e
    unfold u
    omega
  have ht := rank_spread (A:=A) (c:=c) two six good (by omega) (by omega)
    (by unfold u; omega : u+u ≤ cap n) price fit
  have tot := cover_visible A c
  have h := Nat.mul_le_mul_left t room
  rw [mul_left_comm] at h
  have l : ⌊Real.log n⌋₊ ≤ 4096000*(t+1) := by unfold t; omega
  have z := Nat.mul_le_mul_left (n^3) l
  rw [mul_left_comm,mul_add,mul_one,mul_comm (n^3) t] at z
  omega

theorem gap_log_split {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) {k : ℕ} (hk : 2 ≤ k) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (First.ProductProof (n:=n) (q:=q n) (m:=gapSamples n) k) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) +
        n^a * count (fun A : Fin (gapSamples n) → Fin n → ZMod (q n) =>
          LogSplit (sixCost k (k+1)) A ∨ FourthUp k A) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  filter_upwards [gap_six hκ q law hk (a+1),blocks_law hκ q gapSamples law gap_law (a+1),
    modulus_sizes hκ hH law,eventually_ge_atTop 200,
    eventually_ge_atTop (131072000*sixCost k (k+1))] with n est blocks field hn large
  let C := sixCost k (k+1)
  have split : count (fun A : Fin (gapSamples n) → Fin n → ZMod (q n) =>
        Imbalance C A ∨ FourthUp k A) ≤
      count (fun A : Fin (gapSamples n) → Fin n → ZMod (q n) => ¬twoBlocks A) +
      count (fun A : Fin (gapSamples n) → Fin n → ZMod (q n) =>
        LogSplit C A ∨ FourthUp k A) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases ok : twoBlocks A
    · by_cases bad : Imbalance C A ∨ FourthUp k A
      · have e := bad.imp_left (log_of_imbalance hn large field.1 ok)
        rw [ite_eq_left e]; split_ifs <;> omega
      simp [bad]
    simp [ok]; split_ifs <;> omega
  have z := Nat.mul_le_mul_left (n^(a+1)) split
  rw [mul_add] at z
  have big := est.trans (Nat.add_le_add_left (z.trans (Nat.add_le_add_right blocks _)) _)
  rw [pow_succ,mul_comm (n^a),mul_assoc,mul_assoc,← add_assoc,← two_mul] at big
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  rw [mul_add n]
  exact big.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : 2 ≤ n)) _)

end
end TernaryLWE.Extension.Homogeneous
