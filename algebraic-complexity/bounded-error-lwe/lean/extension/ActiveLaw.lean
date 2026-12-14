import SmallHoles

/-! The estimates absorb the cost of all 2^n candidate subsets.
The original random array is sampled over the prime field. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

open Filter

lemma absorb_subsets {n C a : ℕ} (cp : 0 < C) (hn : 2^(4*C) ≤ n)
    (lg : 2*C*(a+1) ≤ n) : 2^n*n^a ≤ n^(n/C) := by
  let d := n / (2*C)
  have bd : a+1 ≤ d := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
  have other : n < (d+1)*(2*C) := (Nat.div_lt_iff_lt_mul (by positivity)).mp
    (show n/(2*C) < d+1 from Nat.lt_succ_self _)
  have size : n ≤ 4*C*d := by
    have := Nat.mul_le_mul_right (2*C) (show d+1 ≤ 2*d by omega)
    exact other.le.trans (this.trans_eq (by ring))
  have more : 2*d ≤ n/C := (Nat.le_div_iff_mul_le cp).mpr (by
    rw [show 2*d*C=2*C*d by ring]; exact Nat.mul_div_le n _)
  have h : 2^n ≤ n^d := (Nat.pow_le_pow_right (by decide) size).trans
    (by rw [pow_mul]; exact Nat.pow_le_pow_left hn _)
  exact (Nat.mul_le_mul_right _ h).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right (show 0 < n from (by positivity : 0 < 2^(4*C)).trans_le hn) (by omega))

theorem active_finite {q n b l N m a : ℕ} [Fact (Nat.Prime q)]
    (hq : 25 ≤ q) (hb : 0 < b) (field : n^10 ≤ q^b) (hn : 3 ≤ n)
    (hl : 0 < l) (samples : m ≤ l^3) (rows : m ≤ n^3)
    (room : 960*b*l ≤ N) (sub : N ≤ n) (absorb : 2^n*n^a ≤ n^N) :
    n^a * count (LargeActive (F:=ZMod q) (m:=m) (n:=n) b N) ≤
      Fintype.card (Fin m → Fin n → ZMod q) := by
  let K := GaloisField q b
  let : Fintype K := Fintype.ofFinite K
  let B : Module.Basis (Fin b) (ZMod q) K :=
    Module.finBasisOfFinrankEq _ _ (GaloisField.finrank q hb.ne')
  have four : (4:K) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff K q 4).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  have prime := Fact.out (p:=Nat.Prime q)
  obtain ⟨t,ht⟩ : ∃ t, q = 2*t+3 := by
    obtain ⟨u,hu⟩ := prime.odd_of_ne_two (by omega)
    exact ⟨u-1,by omega⟩
  have lb := rows.trans ((Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 10)).trans field)
  obtain ⟨A,good⟩ := dense_exact q m l b 4 t 2 ht (by omega) hb.ne' lb samples
  let v := fun i h => copies K A h i
  have ok : GoodCols v := copies_rigid (good 1 (by decide)) (by omega) B four
  let : NeZero l := ⟨hl.ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  apply uniform_active B hb ok hn _ sub rows _ absorb
  · rw [Fintype.card_prod,Fintype.card_fin,dense_variables]
    exact le_trans (le_of_eq (by ring)) room
  rw [field_card B,ZMod.card]
  exact field

lemma sample_room {m : ℕ → ℕ} (samples : SampleLaw m) {C : ℕ} (cp : 0 < C) :
    ∀ᶠ n in atTop, m n ≤ (n/C)^3 := by
  let D := (2*C)^3
  have dp : (0:ℝ) < D := by unfold D; positivity
  filter_upwards [eventually_ge_atTop C,
    samples.2.eventually_lt_const (show (0:ℝ) < 1 / D by positivity)] with n hn h
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ratio : D*m n ≤ n^3 := by
    have h' := (div_lt_div_iff₀ (pow_pos np 3) dp).mp h
    rw [mul_comm,one_mul] at h'
    exact_mod_cast h'.le
  have lo : 1 ≤ n/C := (Nat.le_div_iff_mul_le cp).mpr (by simpa)
  have up : n ≤ 2*C*(n/C) := by
    have h' := (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_self (n/C))
    have h'' := Nat.mul_le_mul_right C (show n/C+1 ≤ 2*(n/C) by omega)
    exact h'.le.trans (h''.trans_eq (by ring))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < D by unfold D; positivity)
  exact ratio.trans ((Nat.pow_le_pow_left up 3).trans_eq (by rw [mul_pow]))

theorem active_law {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) (k a : ℕ) :
    ∃ b C : ℕ, 0 < b ∧ C = shrink (holeCost k)*b ∧
    ∀ᶠ n in atTop, n^a * count (LargeActive (F:=ZMod (q n)) (m:=m n) (n:=n) b (n/C)) ≤
      Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,h⟩ := exists_nat_gt (8/κ)
  have Hpos : 0 < H := by exact_mod_cast (lt_trans (by positivity : 0 < 8/κ) h)
  let b := H*3
  let C := shrink (holeCost k)*b
  let D := 960*b*C
  have bp : 0 < b := by unfold b; positivity
  have cp : 0 < C := by unfold C shrink; positivity
  have dp : 0 < D := by unfold D; positivity
  refine ⟨b,C,bp,rfl,?_⟩
  filter_upwards [modulus_sizes hκ h law,sample_sizes samples,sample_room samples dp,
    eventually_ge_atTop 3,eventually_ge_atTop D,eventually_ge_atTop (2^(4*C)),
    eventually_ge_atTop (2*C*(a+1))] with n big row fit hn hd he hf
  have field : n^10 ≤ q n ^ b := by
    rw [show b = H*3 by rfl,pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 10 ≤ 4*3)).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_left big.2 _)
  have sm : 960*b*(n/D) ≤ n/C := (Nat.le_div_iff_mul_le cp).mpr (by
    rw [show 960*b*(n/D)*C=D*(n/D) by unfold D; ring]
    exact Nat.mul_div_le _ _)
  exact active_finite big.1 bp field hn (Nat.div_pos hd dp) fit (by omega) sm
    (Nat.div_le_self _ _) (absorb_subsets cp he hf)

end
end TernaryLWE.Extension.First
