import ActiveLaw

/-! Rarity of all first-order rank defects under the original sampling
law. All marked families, offsets and nonzero scales are simultaneous. -/
namespace TernaryLWE.Extension.First
open Filter
open scoped Classical
noncomputable section

variable {q n m k : ℕ} [Fact (Nat.Prime q)]

def AtOrder (k j : ℕ) (A : Fin m → Fin n → ZMod q) : Prop :=
  ∃ (H : Family (Fin n)), H.card ≤ n^k ∧ (∀ U ∈ H, U.card = k+3) ∧
    ∃ (b : Fin m → ZMod q) (x : Fin n → ZMod q), (∀ i, x i ≠ 0) ∧
      RankDefect (survives H (k+3) (radius n k)) A b x j

def Higher (k : ℕ) (A : Fin m → Fin n → ZMod q) : Prop :=
  ∃ j, 2 ≤ j ∧ j ≤ k ∧ AtOrder k j A

lemma first_to_active {b : ℕ} (hk : 0 < k) (hn : 16 ≤ n) (hq : 25 ≤ q)
    (rp : 0 < radius n k) (lg : n^k < radius n k ^ (k+1))
    (room : 3*margin n k*n^2 < ((n/4)^3+1023)/1024)
    {A : Fin m → Fin n → ZMod q} (good : TensorGood A) (bad : AtOrder k 1 A) :
    LargeActive b (n/(shrink (holeCost k)*b)) A := by
  obtain ⟨H,bd,all,y,x,hx,defect⟩ := bad
  have th := thick_survives all rp (by
    rw [show k+3-2=k+1 by omega]; exact bd.trans_lt lg)
  obtain ⟨c,h⟩ := (defect_iff th).mp defect
  have six : (6 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 6).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  have sp := h.spread six hx th good (by rw [Fintype.card_fin]; exact room) (by omega)
  apply first_active hk bd all rp lg hn _ six hx h sp
  rw [← mul_assoc,mul_right_comm]
  exact Nat.mul_div_le _ _

theorem first_rare {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (AtOrder (m:=m n) (n:=n) (q:=q n) k 1) ≤
        Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  obtain ⟨b,C,_,rfl,act⟩ := active_law hκ q m law samples k (a+1)
  filter_upwards [tensor_law hκ q m law samples (a+1),act,room_law k,modulus_sizes hκ hH law,
      eventually_ge_atTop 16] with n first second room field hn
  obtain ⟨rp,lg,_,rd⟩ := room
  have split : count (AtOrder (m:=m n) (n:=n) (q:=q n) k 1) ≤
      count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬TensorGood A) +
      count (LargeActive (F:=ZMod (q n)) (m:=m n) (n:=n) b (n/(shrink (holeCost k)*b))) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases ok : TensorGood A
    · by_cases bad : AtOrder k 1 A
      · simp [bad,first_to_active (b:=b) hk hn field.1 rp lg rd ok bad]
      simp [bad]
    simp [ok]; split_ifs <;> omega
  have joint := Nat.mul_le_mul_left (n^(a+1)) split
  rw [mul_add] at joint
  have total := joint.trans (Nat.add_le_add first second)
  rw [← two_mul, pow_succ,mul_comm (n^a),mul_assoc] at total
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ n)).trans total

theorem gap_first_rare {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (AtOrder (m:=gapSamples n) (n:=n) (q:=q n) k 1) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) :=
  first_rare hκ q gapSamples law gap_law hk a

theorem reduce_higher {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (PolyProof (n:=n) (q:=q n) (m:=m n) k) ≤
        Fintype.card (Fin (m n) → Fin n → ZMod (q n)) +
        n^a * count (Higher (n:=n) (q:=q n) (m:=m n) k) := by
  filter_upwards [rank_reduction hκ q m law samples k (a+1),
    first_rare hκ q m law samples hk (a+1),eventually_ge_atTop 2] with n est first hn
  have split : count (badRank (m:=m n) (n:=n) (q:=q n) k) ≤
      count (AtOrder (m:=m n) (n:=n) (q:=q n) k 1) +
      count (Higher (m:=m n) (n:=n) (q:=q n) k) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases bad : badRank k A
    · have h : AtOrder k 1 A ∨ Higher k A := by
        obtain ⟨H,bd,all,b,x,hx,j,pos,le,rank⟩ := bad
        by_cases e : j = 1
        · exact Or.inl ⟨H,bd,all,b,x,hx,e ▸ rank⟩
        exact Or.inr ⟨j,by omega,le,H,bd,all,b,x,hx,rank⟩
      rcases h with ht|ht <;> simp [ht] <;> split_ifs <;> omega
    simp [bad]
  have z := Nat.mul_le_mul_left (n^(a+1)) split
  rw [mul_add] at z
  have big := est.trans (Nat.add_le_add_left (z.trans (Nat.add_le_add_right first _)) _)
  rw [← add_assoc,← two_mul,pow_succ,mul_comm (n^a),mul_assoc,mul_assoc] at big
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  rw [mul_add]
  exact big.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)

end
end TernaryLWE.Extension.First
