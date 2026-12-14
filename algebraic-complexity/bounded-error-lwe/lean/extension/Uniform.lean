import Select

/-! Uniformity over all large coefficient supports. -/
namespace TernaryLWE.Extension
open Filter
open scoped Classical
noncomputable section

def budget (J H : ℕ) := J*(6*(32*(H+1))+2)+1
def sideFloor (K : ℕ) := 4*(32*K+64)
variable {n m s b H J a K : ℕ}

lemma pay_labels (F : Type) [Field F] [Fintype F]
    (lab : n^4 ≤ Fintype.card F^J)
    (hi : m+1 ≤ n^4) (ha : a ≤ n) (large : thin H n < s) (sm : b ≤ n/4) :
    (m+1)*n^a*Fintype.card (Choice F m n s b (n/4)) ≤
      Fintype.card F^(budget J H*s) := by
  let q := Fintype.card F
  have huge : n ≤ q^J := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans lab
  have m1 : m+1 ≤ q^J := hi.trans lab
  have ml := (Nat.le_succ m).trans m1
  have N := (Nat.div_le_self n 4).trans huge
  apply (Nat.mul_le_mul_right _ (show (m+1)*n^a ≤ q^J*(q^J)^a from
    Nat.mul_le_mul m1 (Nat.pow_le_pow_left huge a))).trans
  apply (Nat.mul_le_mul_left _ (label_count (m:=m) (n:=n) (s:=s) (F:=F)
    (b:=b) (N:=n/4))).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left ml s)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left huge _)
      (Nat.mul_le_mul (Nat.pow_le_pow_left N _) (Nat.pow_le_pow_left N _)))))).trans
  change q^J*(q^J)^a*((q^J)^s*(q^s*((q^J)^(3*(n/4))*((q^J)^b*(q^J)^b)))) ≤ q^_
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (Fintype.card_pos (α:=F))
  have big := (Nat.div_lt_iff_lt_mul (by omega : 0 < 32*(H+1))).mp large
  have h : 1+a+s+3*(n/4)+b+b ≤ 6*(s*(32*(H+1)))+2*s := by omega
  unfold budget
  nlinarith [Nat.mul_le_mul_left J h]

lemma width (large : thin H n < s) (hs : s ≤ m)
    (floor : sideFloor K ≤ n/4) (grow : sideFloor K^2*(32*(H+1)) ≤ n)
    (ratio : 125*(32*K+64)*m ≤ n^3) :
    ∃ b, b ≤ n/4 ∧ b^2 ≤ s ∧ 4*(K*s)+16*s+4 ≤ b*s ∧
      32*(K*s)+64 ≤ n/4*(b*b) := by
  let N := n/4
  let b := min N (Nat.sqrt s)
  have sm : b ≤ n/4 := min_le_left _ _
  have small : b^2 ≤ s := by
    rw [sq]
    exact Nat.le_sqrt.mp (min_le_right _ _)
  have big : sideFloor K ≤ b := by
    apply le_min floor
    apply Nat.le_sqrt.mpr
    rw [← sq]
    exact ((Nat.le_div_iff_mul_le (by omega : 0 < 32*(H+1))).mpr grow).trans large.le
  unfold sideFloor at big floor
  have pos : 1 ≤ s := by omega
  have first := Nat.mul_le_mul_right s (show 4*K+20 ≤ b by omega)
  refine ⟨b,sm,small,by nlinarith,?_⟩
  have enough : 32*(K*s)+64 ≤ (32*K+64)*s := by nlinarith
  apply enough.trans
  by_cases full : b = N
  · rw [full]
    have eq : n/4 = N := rfl
    rw [eq]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 125 by decide)
    have power := Nat.pow_le_pow_left (show n ≤ 5*N by unfold N; omega) 3
    have le := Nat.mul_le_mul_left (125*(32*K+64)) hs
    nlinarith
  · have eq : b = Nat.sqrt s := (min_choice N (Nat.sqrt s)).resolve_left full
    have more : s ≤ 4*(b*b) := by
      have up := Nat.lt_succ_sqrt' s
      rw [← eq] at up
      have bp : 1 ≤ b := by omega
      nlinarith [Nat.mul_le_mul_left b bp]
    have small1 := Nat.mul_le_mul_left (32*K+64) more
    have small2 := Nat.mul_le_mul_right (b*b) floor
    nlinarith

theorem heavy_bound (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hn : 64 ≤ n) (hq : 2^32 ≤ Fintype.card F) (lab : n^4 ≤ Fintype.card F^J)
    (hi : m+1 ≤ n^4) (ha : a ≤ n) (floor : sideFloor (budget J H) ≤ n/4)
    (grow : sideFloor (budget J H)^2*(32*(H+1)) ≤ n)
    (ratio : 125*(32*budget J H+64)*m ≤ n^3) :
    n^a * count (Heavy (F:=F) (m:=m) (n:=n) H) ≤ Fintype.card (ArrayM F m n) := by
  let P := fun (A : ArrayM F m n) (i : Fin (m+1)) =>
    thin H n < i.val ∧ Rare i.val (n/4) A
  have bd : count (Heavy (F:=F) (m:=m) (n:=n) H) ≤ ∑ A, count (P A) := by
    rw [count_sum]
    apply Finset.sum_le_sum
    intro A _
    split_ifs with h
    · obtain ⟨c,big,u,rare⟩ := h
      have le : (active c).card ≤ m := (Finset.card_le_univ _).trans (by simp)
      exact Four.positive_count (p:=P A) ⟨(active c).card,by omega⟩ ⟨big,c,rfl,u,rare⟩
    exact Nat.zero_le _
  rw [count_swap] at bd
  have each (i : Fin (m+1)) :
      (m+1)*n^a * count (fun A => P A i) ≤ Fintype.card (ArrayM F m n) := by
    by_cases large : thin H n < i.val
    · obtain ⟨b,sm,bs,room,room'⟩ := width large (Nat.le_of_lt_succ i.isLt) floor grow ratio
      have h := rare_count (by omega : 0 < n/4) sm hq bs room room'
        (pay_labels F lab hi ha large sm)
      simpa only [P,large,true_and] using h
    simp [P,large,count]
  have sum := Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => each i)
  rw [← Finset.mul_sum,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc] at sum
  exact (Nat.mul_le_mul_left _ bd).trans (Nat.le_of_mul_le_mul_left sum (by omega))

end
end TernaryLWE.Extension
