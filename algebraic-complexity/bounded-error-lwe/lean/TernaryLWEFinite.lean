import TernaryLWEMain
import TernaryLWEParameters

/-! Finite degree and proof-size bounds under the original sampling law.
All sufficient conditions on dimensions are arithmetic. The dense and
sparse corollaries have no rank or genericity assumptions. -/
namespace TernaryLWE
open Ext
noncomputable section

variable {q n m D b c l r p : ℕ}

def errorNumerator (q n m D b : ℕ) :=
  33 * (cost q n (m+n) D + 2) * q^m + q^b * (q^n-1) * 5^m

def Estimate (q : ℕ) [Fact (Nat.Prime q)] (n m D b : ℕ) :=
  q^b * count (fun A : Fin m → Fin n → ZMod q => ¬Bounds A D) * q^m ≤
    errorNumerator q n m D b * Fintype.card (Fin m → Fin n → ZMod q)

variable [Fact (Nat.Prime q)]

theorem three_errors (hq : 5 ≤ q) : (ternary (ZMod q)).card = 3 := by
  have two : (2 : ZMod q) ≠ 0 := by
    have H := (CharP.cast_eq_zero_iff (ZMod q) q 2).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using H
  have ne : (1 : ZMod q) ≠ -1 := by
    intro h
    apply two
    rw [show (2 : ZMod q) = 1+1 by norm_num,← sub_neg_eq_add,sub_eq_zero]
    exact h
  simp [ternary,ne]

theorem finite_bounds (hq : 5 ≤ q) (hn : 64 ≤ n) (hd : 5 ≤ D)
    (cap : (D+1)/2 ≤ n) (fits : Fits q n m D b c) :
    Estimate q n m D b := by
  have prime := Fact.out (p := Nat.Prime q)
  obtain ⟨t,ht⟩ : ∃ t, q = 2*t+3 := by
    obtain ⟨u,hu⟩ := prime.odd_of_ne_two (by omega)
    exact ⟨u-1,by omega⟩
  have card : Fintype.card (ZMod q) = 2*t+3 := by rw [ZMod.card]; exact ht
  have estimate := degree_and_size (ι := Fin m) (σ := Fin n) (three_errors hq)
    (by simpa using hn) D t (cost q n (m+n) D + 2) (q^b) card hd (by simpa using cap)
    (uniform_rank q ht fits (by simp; omega) (by simp) (by simp))
    (fun τ _ _ lo hi => uniform_rank q ht fits (by simpa using lo) (by simpa using hi)
      (by rw [Fintype.card_sum,Fintype.card_fin]; simp only [Fintype.card_fin] at hi; omega))
  simp only [ZMod.card,Fintype.card_fin] at estimate
  exact estimate

/-- r = 1 gives the bipartite dimension bound, r = 2 the tripartite bound. -/
theorem dense_bounds (hq : 5 ≤ q) (hn : 64 ≤ n) (hd : 5 ≤ D)
    (cap : (D+1)/2 ≤ n) (hb : b ≠ 0) (hc : c ≠ 0) (hl : l ≠ 0)
    (hr : r ≤ 2) (lab : m+n ≤ q^c) (rows : m+n ≤ l^(r+1))
    (space : (r+1)*l*(D^r*c)*b ≤ n/4) : Estimate q n m D b :=
  finite_bounds hq hn hd cap (dense_fits hb hc (by omega) hl hr lab rows space)

theorem sparse_bounds (hq : 5 ≤ q) (hn : 64 ≤ n) (hd : 5 ≤ D)
    (cap : (D+1)/2 ≤ n) (hb : b ≠ 0) (hc : c ≠ 0) (hp : p ≠ 0) (hl : l ≠ 0)
    (lab : m+n ≤ q^c) (rows : room l D (m+n) p) (space : 3*l*(p*c)*b ≤ n/4) :
    Estimate q n m D b :=
  finite_bounds hq hn hd cap (sparse_fits hb hc hp hl lab rows space)

end
end TernaryLWE
