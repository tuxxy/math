import Puncture

/-! An unconditional polynomial floor on expanded proof size. This
bound comes from necessary sample inputs, irrespective of how much work
the proof does after that. It applies also in the logarithmic gap. -/
namespace TernaryLWE.Extension
open MvPolynomial Filter
open scoped Classical
noncomputable section

def divisor (H : ℕ) := 8*(H+1)
def samplesNeeded (H n : ℕ) := n / divisor H

variable {q n m H a : ℕ}

lemma choose_cube (hn : 12 ≤ n) : n^3 ≤ 384 * (n-n/2).choose 3 := by
  let v := n-n/2-2
  have big : n ≤ 4*v := by unfold v; omega
  have eq := Four.dimension_formula v
  unfold Four.dimension at eq
  have veq : v+2 = n-n/2 := by unfold v; omega
  rw [← veq, show 384 = 64*6 by decide, mul_assoc, eq]
  apply (Nat.pow_le_pow_left big 3).trans
  nlinarith [Nat.zero_le (v^2),Nat.zero_le v]

lemma rank_tail (hn : 64 ≤ n) (hq : 25 ≤ q) (lab : n^4 ≤ q^H) (hm : m ≤ n^3)
    (room : 16*(H*a+1) ≤ n) :
    n^a * (m.choose (samplesNeeded H n) * n.choose (n/2) * q^(samplesNeeded H n)) ≤
      q^(n/2) := by
  let r := samplesNeeded H n
  have nr : 8*(H+1)*r ≤ n := Nat.mul_div_le n _
  have small : n ≤ q^H := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans lab
  have le : m ≤ q^H := hm.trans ((Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)).trans lab)
  have bin : n.choose (n/2) ≤ 2^n := by
    have e : ((Finset.univ : Finset (Fin n)).powersetCard (n/2)).card ≤
        (Finset.univ : Finset (Fin n)).powerset.card :=
      Finset.card_le_card (fun _ h => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1)
    simpa using e
  have masks : n.choose (n/2) ≤ q^(n/4+1) := by
    apply bin.trans
    have h := Nat.pow_le_pow_left (by omega : 2^4 ≤ q) (n/4+1)
    rw [← pow_mul] at h
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans h
  have choices : m.choose r ≤ (q^H)^r :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left le r)
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left small a)
    (Nat.mul_le_mul_right (q^r) (Nat.mul_le_mul choices masks))).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  rw [show 8*(H+1)*r = 8*(H*r+r) by ring] at nr
  omega

variable [Fact (Nat.Prime q)]

def Quartic (H : ℕ) (A : Fin m → Fin n → ZMod q) :=
  LocalSurj A (samplesNeeded H n) ∧
  ∀ (b : Fin m → ZMod q) rows, Script (system A b) rows →
    ∀ p ∈ rows, p ≠ 0 → p.totalDegree ≤ 2 →
      n^4 ≤ (384*divisor H) * size rows

theorem quartic_of_good (hn : 12 ≤ n) (hq : 25 ≤ q) (hm : n ≤ m)
    (hr : divisor H ≤ n) {A : Fin m → Fin n → ZMod q}
    (ok : ¬bad (samplesNeeded H n) (n/2) A) : Quartic H A := by
  have rm : samplesNeeded H n ≤ m := (Nat.div_le_self _ _).trans hm
  have rp : 1 ≤ samplesNeeded H n := Nat.div_pos hr (by unfold divisor; omega)
  have rank := local_surj ok rm (Nat.div_le_self _ _)
  have six : (6 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 6).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  refine ⟨rank,?_⟩
  intro b rows valid p mem nz deg
  have cost (i : Fin m) : (n-n/2).choose 3 ≤ (sample (A i) (b i)).support.card :=
    (Nat.choose_le_choose 3 (many_active ok rm rp (Nat.div_le_self _ _) i).le).trans
      (cubic_cost six _ _)
  have low := size_from_use rank (three_errors (by omega)) b valid mem nz deg cost
  have ns : n ≤ divisor H * (samplesNeeded H n + 1) := by
    unfold samplesNeeded
    have pos : 0 < divisor H := by unfold divisor; omega
    have rem := Nat.mod_lt n pos
    have d := Nat.mod_add_div n (divisor H)
    rw [mul_add,mul_one]
    omega
  calc
    _ = n*n^3 := by ring
    _ ≤ _ := Nat.mul_le_mul ns (choose_cube hn)
    _ = (384*divisor H)*((samplesNeeded H n+1)*(n-n/2).choose 3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low

theorem finite_quartic (hn : 64 ≤ n) (hq : 25 ≤ q) (lab : n^4 ≤ q^H)
    (lo : n ≤ m) (hi : m ≤ n^3) (hr : divisor H ≤ n) (room : 16*(H*a+1) ≤ n) :
    n^a * count (fun A : Fin m → Fin n → ZMod q => ¬Quartic H A) ≤
      Fintype.card (Fin m → Fin n → ZMod q) := by
  have tail := rank_tail hn hq lab hi room
  have est := puncture_count (F:=ZMod q) m n (samplesNeeded H n) (n/2)
  rw [ZMod.card] at est
  have sub : count (fun A : Fin m → Fin n → ZMod q => ¬Quartic H A) ≤
      count (bad (F:=ZMod q) (m:=m) (n:=n) (samplesNeeded H n) (n/2)) := by
    rw [count_eq,count_eq]
    exact Nat.card_le_card_of_injective (fun A =>
      ⟨A.val, Classical.byContradiction fun ok =>
        A.property (quartic_of_good (by omega) hq lo hr ok)⟩)
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  apply (Nat.mul_le_mul_left _ sub).trans
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^(n/2) by positivity)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ est).trans
  rw [← mul_assoc, mul_comm (Fintype.card _)]
  exact Nat.mul_le_mul_right _ tail

theorem asymptotic_quartic (κ : ℝ) (hκ : 0 < κ) :
    ∃ H : ℕ, ∀ (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))],
      ModulusLaw κ q → SampleLaw m → ∀ a : ℕ, ∀ᶠ n in atTop,
        n^a * count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬Quartic H A) ≤
          Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  refine ⟨H,?_⟩
  intro q m _ law samples a
  filter_upwards [modulus_sizes hκ hH law,sample_sizes samples,eventually_ge_atTop 64,
    eventually_ge_atTop (divisor H),eventually_ge_atTop (16*(H*a+1))]
    with n large bounds hn hr room
  exact finite_quartic hn large.1 large.2 (by omega) (by omega) hr room

end
end TernaryLWE.Extension
