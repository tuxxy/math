import SmallMix

/-! The concrete sample sequence and the reduction to combinations
with more than a linear number (up to a fixed factor) of active labels. -/
namespace TernaryLWE.Extension
open Filter Topology MvPolynomial
open scoped Classical
noncomputable section

def gapSamples (n : ℕ) := ⌊(n:ℝ)^3/Real.log n⌋₊

theorem gap_law : SampleLaw gapSamples := by
  have large : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  constructor
  · apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop a] with n hn le
    have big : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have np : 0 < (n:ℝ) := by linarith
    have lg := Real.log_pos big
    have enough : n^2 ≤ gapSamples n := by
      apply Nat.le_floor
      rw [le_div_iff₀ lg]
      push_cast
      exact (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos np).trans
        (sub_le_self _ (by norm_num))) (sq_nonneg _)).trans (by ring_nf; exact le_rfl)
    rw [le_div_iff₀ np]
    exact (mul_le_mul_of_nonneg_right le np.le).trans (by
      rw [← sq]; exact_mod_cast enough)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (large.const_div_atTop 1)
    · exact Eventually.of_forall fun _ => by positivity
    filter_upwards [eventually_ge_atTop 2] with n hn
    have big : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have np : 0 < (n:ℝ) := by linarith
    have lg := Real.log_pos big
    rw [div_le_div_iff₀ (by positivity) lg,one_mul]
    exact (le_div_iff₀ lg).mp (Nat.floor_le (by positivity))

theorem gap_quartic (κ : ℝ) (hκ : 0 < κ) :
    ∃ H : ℕ, ∀ (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))],
      ModulusLaw κ q → ∀ a : ℕ, ∀ᶠ n in atTop,
        n^a * count (fun A : Fin (gapSamples n) → Fin n → ZMod (q n) => ¬Quartic H A) ≤
          Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,h⟩ := asymptotic_quartic κ hκ
  exact ⟨H,fun q _ law => h q gapSamples law gap_law⟩

def thin (H n : ℕ) := n / (32*(H+1))

variable {q n m H a : ℕ}

lemma small_tail (hn : 64 ≤ n) (hq : 2^32 ≤ q) (lab : n^4 ≤ q^H) (hm : m ≤ n^3)
    (room : 32*(H*a+1) ≤ n) :
    n^a * (m.choose (thin H n) * n.choose (n/8) * q^(thin H n)) ≤
      q^(n/8) := by
  let r := thin H n
  have nr : 32*(H+1)*r ≤ n := Nat.mul_div_le n _
  have small : n ≤ q^H := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans lab
  have le : m ≤ q^H := hm.trans ((Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)).trans lab)
  have bin : n.choose (n/8) ≤ 2^n := by
    have e : ((Finset.univ : Finset (Fin n)).powersetCard (n/8)).card ≤
        (Finset.univ : Finset (Fin n)).powerset.card :=
      Finset.card_le_card (fun _ h => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1)
    simpa using e
  have masks : n.choose (n/8) ≤ q^(n/32+1) := by
    apply bin.trans
    have h := Nat.pow_le_pow_left (by omega : 2^32 ≤ q) (n/32+1)
    rw [← pow_mul] at h
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans h
  have choices : m.choose r ≤ (q^H)^r :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left le r)
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left small a)
    (Nat.mul_le_mul_right (q^r) (Nat.mul_le_mul choices masks))).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  rw [show 32*(H+1)*r = 32*(H*r+r) by ring] at nr
  omega


def Heavy {F : Type} [Field F] [DecidableEq F] (H : ℕ) (A : Fin m → Fin n → F) :=
  ∃ (c : Fin m → F), thin H n < (active c).card ∧
    ∃ u : Box (Fin n) (n/4), 1024 * count (fun z => cell A c u z ≠ 0) < (n/4)^3

variable [Fact (Nat.Prime q)]

theorem reduction (hn : 64 ≤ n) (hq : 25 ≤ q) (lo : n ≤ m) (hr : 32*(H+1) ≤ n)
    {A : Fin m → Fin n → ZMod q} (ok : ¬bad (thin H n) (n/8) A)
    {b : Fin m → ZMod q} {rows : List (MvPolynomial (Fin n) (ZMod q))} {v : ℕ}
    (paid : Paid (system A b) rows v) {p : MvPolynomial (Fin n) (ZMod q)}
    (appears : p ∈ rows) (nz : p ≠ 0) (low : p.totalDegree ≤ 2)
    (cheap : (5^4*1024)*v < n^4) : Heavy H A := by
  have six : (6 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 6).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  have no : ¬BoxDistance A (n/4) (((n/4)^3+1023)/1024) :=
    fun d => cheap.not_ge (quartic_products (three_errors (by omega)) six hn d paid appears nz low)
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

theorem small_bad_count (hn : 64 ≤ n) (hq : 2^32 ≤ q) (lab : n^4 ≤ q^H)
    (hi : m ≤ n^3) (room : 32*(H*a+1) ≤ n) :
    n^a * count (bad (F:=ZMod q) (m:=m) (n:=n) (thin H n) (n/8)) ≤
      Fintype.card (Fin m → Fin n → ZMod q) := by
  have tail := small_tail hn hq lab hi room
  have est := puncture_count (F:=ZMod q) m n (thin H n) (n/8)
  rw [ZMod.card] at est
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^(n/8) by positivity)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ est).trans
  rw [← mul_assoc, mul_comm (Fintype.card _)]
  exact Nat.mul_le_mul_right _ tail

def CheapProducts (A : Fin m → Fin n → ZMod q) : Prop :=
  ∃ b rows v, Paid (system A b) rows v ∧ (5^4*1024)*v < n^4 ∧
    ∃ p ∈ rows, p ≠ 0 ∧ p.totalDegree ≤ 2

/-- Only the heavy combination count on the right is still needed for
the multiplication-only result. There is no union bound over scripts. -/
theorem asymptotic_reduction (κ : ℝ) (hκ : 0 < κ) :
    ∃ H : ℕ, ∀ (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))],
      ModulusLaw κ q → SampleLaw m → ∀ a : ℕ, ∀ᶠ n in atTop,
        n^a * count (CheapProducts (q:=q n) (m:=m n) (n:=n)) ≤
          Fintype.card (Fin (m n) → Fin n → ZMod (q n)) +
          n^a * count (Heavy (F:=ZMod (q n)) (m:=m n) (n:=n) H) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  refine ⟨H,?_⟩
  intro q m _ law samples a
  filter_upwards [modulus_sizes hκ hH law,sample_sizes samples,eventually_ge_atTop 64,
    eventually_ge_atTop (32*(H+1)),eventually_ge_atTop (32*(H*a+1)),
    eventually_ge_atTop ((2^32)^H+1)]
    with n large bounds hn hr room hq
  have big : 2^32 ≤ q n := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le H
    have := Nat.le_self_pow (by decide : 4 ≠ 0) n
    omega
  have count_split : count (CheapProducts (q:=q n) (m:=m n) (n:=n)) ≤
      count (bad (F:=ZMod (q n)) (m:=m n) (n:=n) (thin H n) (n/8)) +
      count (Heavy (F:=ZMod (q n)) (m:=m n) (n:=n) H) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases ok : bad (thin H n) (n/8) A
    · simp [ok]; split_ifs <;> omega
    by_cases cheap : CheapProducts A
    · obtain ⟨b,rows,v,paid,small,p,mem,nz,deg⟩ := cheap
      have hh := reduction hn large.1 (by omega) hr ok paid mem nz deg small
      simp [hh]; split_ifs <;> omega
    simp [cheap]
  apply (Nat.mul_le_mul_left _ count_split).trans
  rw [mul_add]
  exact Nat.add_le_add_right (small_bad_count hn big large.2 (by omega) room) _

end
end TernaryLWE.Extension
