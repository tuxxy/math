import Products

/-! Extract the cubic tensor distance event directly, so the same
random matrix event can be used at every fixed shift order. -/
namespace TernaryLWE.Extension
open Filter
open scoped Classical
noncomputable section

def TensorGood {q n m : ℕ} [Fact (Nat.Prime q)] (A : Fin m → Fin n → ZMod q) :=
  Distance A (n/4) (((n/4)^3+1023)/1024)

lemma tensor_good {q n m H : ℕ} [Fact (Nat.Prime q)] (lo : n ≤ m) (hr : 32*(H+1) ≤ n)
    {A : Fin m → Fin n → ZMod q} (ok : ¬bad (thin H n) (n/8) A) (heavy : ¬Heavy H A) :
    TensorGood A := by
  apply of_boxes (N:=n/4) (by rw [Fintype.card_fin]; omega)
  by_contra no
  apply heavy
  unfold BoxDistance at no
  push Not at no
  obtain ⟨c,ne,u,small⟩ := no
  refine ⟨c,?_,u,by omega⟩
  by_contra! h
  have low := small_cells ok ((Nat.div_le_self _ _).trans lo)
    (Nat.div_pos hr (by omega)) (by omega : n/8 ≤ n/4) u c ne h
  have big := Nat.pow_le_pow_left (by omega : n/4 ≤ 2*(n/4-n/8)) 3
  rw [mul_pow] at big
  omega

theorem tensor_law {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬TensorGood A) ≤
        Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  filter_upwards [heavy_rare hκ q m law samples H (a+1),modulus_sizes hκ hH law,sample_sizes samples,eventually_ge_atTop 64,
    eventually_ge_atTop (32*(H+1)),eventually_ge_atTop (32*(H*(a+1)+1)),
    eventually_ge_atTop ((2^32)^H+1)]
    with n second large bounds hn hr room hq
  have big : 2^32 ≤ q n := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le H
    have := Nat.le_self_pow (by decide : 4 ≠ 0) n
    omega
  have le : count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬TensorGood A) ≤
      count (bad (F:=ZMod (q n)) (m:=m n) (n:=n) (thin H n) (n/8)) +
      count (Heavy (F:=ZMod (q n)) (m:=m n) (n:=n) H) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases ok : bad (thin H n) (n/8) A
    · simp [ok]; split_ifs <;> omega
    by_cases h : Heavy H A
    · simp [h]; split_ifs <;> omega
    have good := tensor_good (by omega) hr ok h
    simp [good]
  have first := small_bad_count (m:=m n) hn big large.2 (by omega) room
  have joint := Nat.mul_le_mul_left (n^(a+1)) le
  rw [mul_add] at joint
  have total := joint.trans (Nat.add_le_add first second)
  rw [← two_mul, pow_succ,mul_comm (n^a),mul_assoc] at total
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ n)).trans total

end
end TernaryLWE.Extension
