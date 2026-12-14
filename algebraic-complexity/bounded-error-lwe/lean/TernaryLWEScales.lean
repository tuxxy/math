import TernaryLWECounting

/-! Integer inequalities for the three asymptotic scales.
No conversion to floating-point roots or logarithms is needed. -/
namespace TernaryLWE
noncomputable section

def bits (n : ℕ) := Nat.log 2 n + 1
def slack (H : ℕ) := 2048 * H^2

/-- The three alternatives are the fourth, ninth and seventh power
tests, respectively. Using m+n rows pays for the added basis rows. -/
def Scale (n m D H : ℕ) : Prop :=
  (m+n) * (slack H * D^2)^2 ≤ n^2 ∨
  (m+n) * (slack H * D^3)^3 ≤ n^3 ∨
  (m+n) * (slack H)^3 * D^7 * bits n ^ 2 ≤ n^3

variable {n m q H D l : ℕ}

theorem allocate {w a s y : ℕ} (hw : 0 < w) (ha : 0 < a) (hy : 0 < y)
    (ys : y ≤ s) (enough : s * (2*w)^a ≤ n^a * y) :
    ∃ l : ℕ, l ≠ 0 ∧ w*l ≤ n ∧ s ≤ l^a * y := by
  have fit : 2*w ≤ n := by
    apply (Nat.pow_le_pow_iff_left ha.ne').mp
    apply Nat.le_of_mul_le_mul_left _ hy
    rw [mul_comm y (n^a)]
    exact (Nat.mul_le_mul_right _ ys).trans enough
  let l := n / w
  have eq := Nat.mod_add_div n w
  have rem := Nat.mod_lt n hw
  have hl : 1 ≤ l := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  refine ⟨l,by omega,Nat.mul_div_le _ _,?_⟩
  have lower : n ≤ l * (2*w) := by
    have mul := Nat.mul_le_mul_left w hl
    change n % w + w * l = n at eq
    rw [show l*(2*w) = 2*(w*l) by ring]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*w)^a by positivity)
  calc
    _ ≤ n^a * y := enough
    _ ≤ (l*(2*w))^a * y := by gcongr
    _ = _ := by rw [mul_pow l]; ring

theorem sparse_room (hn : 64 ≤ n) (hd : 16*bits n < D) (dm : D^2 ≤ m)
    (hl : l ≤ n) (rows : m*D ≤ l^3 * bits n) :
    room l D m (16*D*bits n) := by
  let L := bits n
  have lp : 0 < L := Nat.succ_pos _
  have ge : n ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have lg : 3*l+1 ≤ 2^(2*L) := by
    rw [mul_comm 2 L, pow_mul]
    exact (show 3*l+1 ≤ n^2 by nlinarith).trans (Nat.pow_le_pow_left ge _)
  have dp : 0 < D := by change 16*L < D at hd; omega
  apply union_small
  · have card := blocks_card (Vertices l) D
    simp only [Vertices,Fintype.card_prod,Fintype.card_fin] at card
    calc
      _ ≤ (2^(2*L))^D * 2^(2*L) :=
        Nat.mul_le_mul (card.trans (Nat.pow_le_pow_left lg _)) (by omega)
      _ = 2^(2*L*D+2*L) := by rw [pow_add,pow_mul 2 (2*L)]
      _ < _ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
        (show 2*L*D+2*L < 16*D*L+1 by nlinarith [Nat.mul_le_mul_right L dp])
  · calc
      _ = 8*D*(m*D) := by ring
      _ ≤ 8*D*(l^3*bits n) := Nat.mul_le_mul_left _ rows
      _ = l^3*(8*D*bits n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
  · have hh : 16*D*bits n < D^2 := by nlinarith
    omega
  · apply Nat.le_of_mul_le_mul_right _ lp
    exact (Nat.mul_le_mul_left _ (show L ≤ D by change 16*L < D at hd; omega)).trans rows
  · omega

theorem fits_of_scale (hn : 64 ≤ n) (hH : H ≠ 0) (hd : 5 ≤ D)
    (lab : m+n ≤ q^H) (scale : Scale n m D H) :
    Fits q n m D (2*H*D) H := by
  have hp : 0 < H := by omega
  have dp : 0 < D := by omega
  have hb : 2*H*D ≠ 0 := by positivity
  have triple (h : (m+n) * (48*H^2*D^3)^3 ≤ n^3) :
      Fits q n m D (2*H*D) H := by
    obtain ⟨l,hl,space,rows⟩ := allocate (n := n) (w := 24*H^2*D^3)
      (a := 3) (y := 1) (s := m+n) (by positivity) (by decide) (by decide)
      (by omega) (by convert h using 1 <;> ring)
    rw [mul_one] at rows
    apply dense_fits (r := 2) hb hH (by omega) hl (by decide) lab rows
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    convert space using 1
    ring
  rcases scale with first | second | third
  · obtain ⟨l,hl,space,rows⟩ := allocate (n := n) (w := 1024*H^2*D^2)
      (a := 2) (y := 1) (s := m+n) (by positivity) (by decide) (by decide)
      (by omega) (by unfold slack at first; convert first using 1 <;> ring)
    rw [mul_one] at rows
    apply dense_fits (r := 1) hb hH (by omega) hl (by decide) lab rows
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [show (1+1)*l*(D^1*H)*(2*H*D)*4 = 16*H^2*D^2*l by ring]
    apply le_trans _ space
    gcongr; norm_num
  · apply triple
    apply le_trans _ second
    unfold slack
    gcongr; norm_num
  · have lp : 0 < bits n := Nat.succ_pos _
    by_cases small : D ≤ 16*bits n
    · apply triple
      apply le_trans _ third
      calc
        _ = (m+n) * (48*H^2)^3 * D^7 * D^2 := by ring
        _ ≤ (m+n) * (48*H^2)^3 * D^7 * (16*bits n)^2 := by gcongr
        _ = (48^3*16^2)*((m+n)*H^6*D^7*bits n^2) := by ring
        _ ≤ 2048^3*((m+n)*H^6*D^7*bits n^2) := by gcongr; norm_num
        _ = _ := by unfold slack; ring
    let w := 384 * H^2 * D^2 * bits n
    have wp : 0 < w := by unfold w; positivity
    have enough : ((m+n)*D) * (2*w)^3 ≤ n^3 * bits n := by
      calc
        _ = ((m+n) * (768*H^2)^3 * D^7 * bits n^2) * bits n := by unfold w; ring
        _ ≤ _ := by
          apply Nat.mul_le_mul_right
          apply le_trans _ third
          unfold slack
          gcongr; norm_num
    obtain ⟨l,hl,space,rows⟩ := allocate wp (by decide : 0 < 3) lp (by
      have := Nat.mul_le_mul_right D (show 1 ≤ m+n by omega)
      omega) enough
    have ln : l ≤ n := (Nat.le_mul_of_pos_left l wp).trans space
    have dn : D^2 ≤ n := by
      have hh : D^2 ≤ w := by
        apply le_trans _ (Nat.le_mul_of_pos_right _ lp)
        exact Nat.le_mul_of_pos_left _ (by positivity)
      exact hh.trans ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hl)).trans space)
    apply sparse_fits hb hH (by positivity) hl lab
      (sparse_room hn (by omega) (by omega) ln rows)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    unfold w at space
    convert space using 1
    ring

end
end TernaryLWE
