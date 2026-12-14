import ThirdSlice

/-! A finite tail for a fixed coefficient support and a fixed subbox.
The exponent E can be chosen to pay for all coefficient and label choices. -/
namespace TernaryLWE.Extension
open Module
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] {b s N E : ℕ}

lemma low_tail (q2 : 2 ≤ Fintype.card F) (bs : b^2 ≤ s)
    (room : 4*E+16*s+4 ≤ b*s) :
    2 * Fintype.card F^E * count (fun p : Fin s → Pair F b =>
      finrank F (space p) ≤ b^2/8) ≤ Fintype.card (Fin s → Pair F b) := by
  let q := Fintype.card F
  let k := b^2/8
  have ks : 8*k ≤ s := (Nat.mul_div_le _ _).trans bs
  apply (Nat.mul_le_mul_left _ (rank_count F b s k (by omega) (Nat.mul_div_le _ _))).trans
  have card : Fintype.card (Fin s → Pair F b) = (q^(2*b))^s := by
    simp [q,Pair,Vec,two_mul,pow_add]
  rw [card]
  have z : 2*q^E ≤ q^(E+1) := by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ q2
  have w : 2*q^(b+b/2) ≤ q^(b+b/2+1) := by
    rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ q2
  apply (Nat.mul_le_mul z (Nat.mul_le_mul (Nat.pow_le_pow_left q2 s)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w (s-k))))).trans
  change q^(E+1) * (q^s * ((q^(2*b))^k * (q^(b+b/2+1))^(s-k))) ≤ _
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by unfold q; omega)
  have cut := Nat.mul_le_mul_left b ks
  have half := Nat.mul_le_mul_right (s-k) (show 2*(b/2) ≤ b by omega)
  have more := Nat.mul_le_mul_left b (Nat.sub_add_cancel (by omega : k ≤ s)).le
  have less := Nat.mul_le_mul_left b (Nat.sub_add_cancel (by omega : k ≤ s)).ge
  nlinarith [Nat.zero_le (b*k), show s-k ≤ s by omega]

lemma high_tail (q2 : 2^32 ≤ Fintype.card F) (p : Fin s → Pair F b)
    (large : b^2/8 < finrank F (space p)) (room : 32*E+64 ≤ N*(b*b)) :
    2 * Fintype.card F^E * count (fun z : Fin N → Vec F s =>
      entries p z ≤ N*(b*b)/1024) ≤ Fintype.card (Fin N → Vec F s) := by
  let q := Fintype.card F
  let d := N*(b*b)
  have high : d < 8*(finrank F (space p)*N) := by
    have h := Nat.mul_lt_mul_of_pos_left (show b^2 < 8*finrank F (space p) by omega)
      (by cases N <;> simp_all : 0 < N)
    unfold d
    nlinarith
  have masks : 2^d ≤ q^(d/32+1) := by
    have z := Nat.pow_le_pow_left q2 (d/32+1)
    rw [← pow_mul] at z
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans z
  have z : 2*q^E ≤ q^(E+1) := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (by unfold q; omega)
  have goal : 2*q^E*(2^d*q^(d/1024)) ≤ q^(finrank F (space p)*N) := by
    apply (Nat.mul_le_mul z (Nat.mul_le_mul_right _ masks)).trans
    rw [← pow_add,← pow_add]
    apply Nat.pow_le_pow_right Fintype.card_pos
    change 32*E+64 ≤ d at room
    omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α:=F)) (finrank F (space p)*N))
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ (slice_count p N (d/1024))).trans
  rw [← mul_assoc, mul_comm (Fintype.card (Fin N → Vec F s))]
  exact Nat.mul_le_mul_right _ goal

abbrev Draw (F : Type) (s b N : ℕ) := (Fin s → Pair F b) × (Fin N → Vec F s)
def sparseDraw (z : Draw F s b N) := entries z.1 z.2 ≤ N*(b*b)/1024

theorem subbox_bound (q2 : 2^32 ≤ Fintype.card F) (bs : b^2 ≤ s)
    (room : 4*E+16*s+4 ≤ b*s) (room' : 32*E+64 ≤ N*(b*b)) :
    Fintype.card F^E * count (sparseDraw (F:=F) (s:=s) (b:=b) (N:=N)) ≤
      Fintype.card (Draw F s b N) := by
  let U := Fin s → Pair F b
  let Z := Fin N → Vec F s
  let poor := fun p : U => finrank F (space p) ≤ b^2/8
  let cost := 2*Fintype.card F^E
  have each (p : U) : cost * count (fun z : Z => entries p z ≤ N*(b*b)/1024) ≤
      cost * (if poor p then 1 else 0)*Fintype.card Z + Fintype.card Z := by
    by_cases h : poor p
    · rw [ite_eq_left h,mul_one]
      exact (Nat.mul_le_mul_left _ (Finset.card_le_univ _)).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right h,mul_zero,zero_mul,zero_add]
      exact high_tail q2 p (lt_of_not_ge h) room'
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => each p)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,smul_eq_mul] at all
  have iden : (∑ p : U, if poor p then 1 else 0 : ℕ) = count poor := by
    rw [count_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : poor i <;> simp [h]
  rw [iden] at all
  have eq : count (sparseDraw (F:=F) (s:=s) (b:=b) (N:=N)) =
      ∑ p : U, count (fun z : Z => entries p z ≤ N*(b*b)/1024) := by
    simp only [count_sum,Fintype.sum_prod_type,sparseDraw]
    rfl
  rw [eq]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← mul_assoc, Fintype.card_prod, two_mul (Fintype.card _ * Fintype.card _)]
  exact all.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (low_tail (by omega : 2 ≤ Fintype.card F) bs room)) _)

end
end TernaryLWE.Extension
