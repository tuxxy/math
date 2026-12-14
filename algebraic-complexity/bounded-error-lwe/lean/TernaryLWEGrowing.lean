import TernaryLWEScales

/-! A finite, uniform form of the growing-degree and proof-size bounds.
At every admissible scale the exceptional fraction is at most n⁻ᴰ.
This module works with exact counts; the event includes all offsets. -/
namespace TernaryLWE
open Ext
noncomputable section

variable {q n m D H : ℕ}

theorem scale_cap (hn : 64 ≤ n) (hd : 5 ≤ D) (hh : H ≠ 0) (good : Scale n m D H) :
    H*D ≤ n := by
  have sh : H ≤ slack H := by unfold slack; nlinarith
  have M : 1 ≤ m+n := by omega
  rcases good with a | b | c
  · have h : (H*D)^2 ≤ (m+n) * (slack H * D^2)^2 := by
      apply le_trans _ (Nat.le_mul_of_pos_left _ M)
      gcongr; exact Nat.le_self_pow (by decide : 2 ≠ 0) _
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (h.trans a)
  · have h : (H*D)^3 ≤ (m+n) * (slack H * D^3)^3 := by
      apply le_trans _ (Nat.le_mul_of_pos_left _ M)
      gcongr; exact Nat.le_self_pow (by decide : 3 ≠ 0) _
    exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (h.trans b)
  · have lp : 0 < bits n := Nat.succ_pos _
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    apply le_trans _ c
    rw [mul_pow]
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos lp 2))
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left sh _).trans (Nat.le_mul_of_pos_left _ M))
      (Nat.pow_le_pow_right (by omega) (by decide))

theorem rank_error (hn : 64 ≤ n) (hd : 5 ≤ D) (hh : H ≠ 0) (hq : 25 ≤ q)
    (lab : n^4 ≤ q^H) (rows : m+n ≤ n^3) (cap : D ≤ n) :
    2 * n^D * (33 * (cost q n (m+n) D + 2)) ≤ q^(2*H*D) := by
  have np : 1 ≤ n := by omega
  have bound : cost q n (m+n) D ≤ n^(2*D+4)*q := by
    calc
      _ ≤ n * (n^3 * (n^2)^D * q) := by unfold cost; gcongr; nlinarith
      _ = _ := by rw [← pow_mul,pow_add]; ring
  have high : 2 ≤ n^(2*D+4)*q :=
    le_trans (by omega : 2 ≤ q) (Nat.le_mul_of_pos_left _ (by positivity))
  have sub : 4*(2*D-1) ≥ 3*D+6 := by omega
  calc
    _ ≤ 2 * n^D * (33 * (2*(n^(2*D+4)*q))) := by gcongr; omega
    _ = 132 * n^(3*D+4) * q := by rw [show 3*D+4 = D+(2*D+4) by omega,pow_add n D]; ring
    _ ≤ n^2 * n^(3*D+4) * q := by gcongr; nlinarith
    _ = n^(3*D+6) * q := by rw [← pow_add]; congr 2; omega
    _ ≤ n^(4*(2*D-1)) * q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right np sub)
    _ = (n^4)^(2*D-1) * q := by rw [pow_mul]
    _ ≤ (q^H)^(2*D-1) * q := by gcongr
    _ = q^(H*(2*D-1)+1) := by rw [pow_succ,pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by omega)
      have := Nat.mul_le_mul_left H (show 1 ≤ 2*D by omega)
      rw [Nat.mul_sub, mul_one,show 2*H*D = H*(2*D) by ring]
      omega

theorem collision_error (hn : 64 ≤ n) (hd : 5 ≤ D) (hq : 25 ≤ q)
    (lab : n^4 ≤ q^H) (rows : 4*n ≤ m) (cap : H*D ≤ n) :
    2 * n^D * (q^n - 1) * 5^m ≤ q^m := by
  have top : 2 * n^D ≤ q^n := by
    calc
      _ ≤ n * n^D := by gcongr; omega
      _ = n^(1+D) := by rw [pow_add,pow_one]
      _ ≤ n^(4*D) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (n^4)^D := pow_mul n 4 D
      _ ≤ (q^H)^D := by gcongr
      _ = q^(H*D) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) cap
  have last : q^(2*n) * 5^m ≤ q^m := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le rows
    rw [pow_add 5,pow_add q (4*n),← mul_assoc]
    have big : 5^(4*n) ≤ q^(2*n) := by
      rw [show 4*n = 2*(2*n) by omega,pow_mul]
      exact Nat.pow_le_pow_left hq _
    calc
      _ ≤ q^(2*n) * q^(2*n) * q^z := by gcongr; omega
      _ = _ := by rw [← pow_add,show 2*n+2*n=4*n by omega]
  apply le_trans _ last
  rw [two_mul n,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul top (Nat.sub_le _ _))

theorem numerical_error (hn : 64 ≤ n) (hd : 5 ≤ D) (hh : H ≠ 0) (hq : 25 ≤ q)
    (lab : n^4 ≤ q^H) (large : 4*n ≤ m) (small : m+n ≤ n^3) (cap : H*D ≤ n) :
    n^D * errorNumerator q n m D (2*H*D) ≤ q^(2*H*D) * q^m := by
  have dn := (Nat.le_mul_of_pos_left D (Nat.pos_of_ne_zero hh)).trans cap
  have a := rank_error hn hd hh hq lab small dn
  have b := collision_error hn hd hq lab large cap
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = (2 * n^D * (33 * (cost q n (m+n) D + 2))) * q^m +
        q^(2*H*D) * (2 * n^D * (q^n-1) * 5^m) := by unfold errorNumerator; ring
    _ ≤ q^(2*H*D)*q^m + q^(2*H*D)*q^m :=
      Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_left _ b)
    _ = _ := (two_mul _).symm

/-- At every one of the three scales the failure fraction is at most
1/n^D. The matrix event gives both lower bounds uniformly in b, including
the planted and inconsistent cases. -/
theorem growing_bounds [Fact (Nat.Prime q)] (hn : 64 ≤ n) (hd : 5 ≤ D)
    (hh : H ≠ 0) (hq : 25 ≤ q) (lab : n^4 ≤ q^H) (large : 4*n ≤ m)
    (small : m+n ≤ n^3) (scale : Scale n m D H) :
    n^D * count (fun A : Fin m → Fin n → ZMod q => ¬Bounds A D) ≤
      Fintype.card (Fin m → Fin n → ZMod q) := by
  have cap := scale_cap hn hd hh scale
  have dn := (Nat.le_mul_of_pos_left D (Nat.pos_of_ne_zero hh)).trans cap
  have labels := small.trans ((Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)).trans lab)
  have fits := fits_of_scale hn hh hd labels scale
  have estimate := finite_bounds (by omega : 5 ≤ q) hn hd (by omega) fits
  unfold Estimate at estimate
  have bound := numerical_error hn hd hh hq lab large small cap
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q^(2*H*D) * q^m by positivity)
  calc
    _ = n^D * (q^(2*H*D) * count (fun A : Fin m → Fin n → ZMod q => ¬Bounds A D) * q^m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ estimate
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ bound

end
end TernaryLWE
