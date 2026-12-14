import Neighbours
import DistanceLaw

/-! Any proof with at most n^k monomial occurrences on multiplication
lines forces a non-liftable, spread-out cancellation of order 1 to k.
The exceptional probability counts only the original matrix sample. -/
namespace TernaryLWE.Extension
open Filter MvPolynomial
open scoped Classical
noncomputable section

def loss (k : ℕ) := 768000 * (2^(k+3)*(k+3))
def radius (n k : ℕ) := n / loss k
def margin (n k : ℕ) := 2^(k+3)*((k+3)*radius n k)

lemma room_law (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < radius n k ∧ n^k < (radius n k)^(k+1) ∧ k < n/4 ∧
      3*margin n k*n^2 < ((n/4)^3+1023)/1024 := by
  let C := loss k
  have pos : 0 < C := by unfold C loss; positivity
  filter_upwards [eventually_ge_atTop (C*((2*C)^k+1)),eventually_ge_atTop 64,
    eventually_ge_atTop (4*(k+1))] with n big hn hk
  let R := radius n k
  have lg : (2*C)^k < R := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rwa [mul_comm]
  have rp : 0 < R := by omega
  refine ⟨rp,?_,by omega,?_⟩
  · have up : n ≤ 2*C*R := by
      have h := (Nat.div_lt_iff_lt_mul pos).mp (show n/C < R+1 by exact Nat.lt_succ_self _)
      have := Nat.mul_le_mul_right C (show R+1 ≤ 2*R by omega)
      exact h.le.trans (this.trans_eq (by ring))
    apply lt_of_le_of_lt (Nat.pow_le_pow_left up k)
    rw [mul_pow,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right lg (show 0 < R^k by positivity)
  have bd : 768000*margin n k ≤ n := by
    have hh := Nat.mul_div_le n (loss k)
    unfold margin radius
    convert hh using 1
    unfold loss
    ring
  have e : 2*128000*(3*margin n k*n^2) ≤ n^3 := by
    calc
      _ = 768000*margin n k*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ bd
      _ = _ := by ring
  have f : n^3 ≤ 128000*(((n/4)^3+1023)/1024) := by
    have le := Nat.pow_le_pow_left (by omega : n ≤ 5*(n/4)) 3
    rw [mul_pow] at le
    omega
  have : 0 < n^3 := by positivity
  omega

variable {q n m : ℕ} [Fact (Nat.Prime q)]

/-- A finite system involving only cubics, face sets and linear maps.
There is no quantifier over proof lists in the obstruction. -/
def Obstruction (k : ℕ) (A : Fin m → Fin n → ZMod q) (b : Fin m → ZMod q) : Prop :=
  ∃ H : Family (Fin n), H.card ≤ n^k ∧ (∀ U ∈ H, U.card = k+3) ∧
    let L := survives H (k+3) (radius n k)
    Thick L (k+3) (margin n k) ∧
    ∃ (x : Fin n → ZMod q), (∀ i, x i ≠ 0) ∧
      ∃ (j : ℕ), 0 < j ∧ j ≤ k ∧
        ∃ c : Table (Fin n) (Fin m) (ZMod q), Fall L A b x j c ∧ Spread (n/4) c ∧
          ∀ T, c T ≠ 0 → n/4 ≤ j + (near c T).card ∧
            ((n/4)^3+1023)/1024 ≤ 3*margin n k*n^2 +
              ∑ V ∈ near c T, n^(3-(V \ T).card)

def Forces (k : ℕ) (A : Fin m → Fin n → ZMod q) : Prop :=
  ∀ b rows v, Paid (system A b) rows v → v ≤ n^k →
    ∀ p ∈ rows, p ≠ 0 → p.totalDegree ≤ 2 → Obstruction k A b

theorem force_of_distance (k : ℕ) {A : Fin m → Fin n → ZMod q}
    (good : TensorGood A) (hq : 25 ≤ q) (rp : 0 < radius n k)
    (lg : n^k < (radius n k)^(k+1)) (lt : k < n/4)
    (room : 3*margin n k*n^2 < ((n/4)^3+1023)/1024) : Forces k A := by
  have six : (6 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 6).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  intro b rows v valid cheap p mem nz low
  obtain ⟨H,bd,all,th,x,hx,j,hj,c,h⟩ :=
    short_fall (three_errors (by omega)) valid mem nz low rp (d:=k) (cheap.trans_lt lg)
  have sp := h.spread six hx th good (by rw [Fintype.card_fin]; exact room) (by omega)
  refine ⟨H,bd.trans cheap,all,th,x,hx,j,h.positive sp (by omega),hj,c,h,sp,?_⟩
  intro T nt
  refine ⟨h.many sp nt,?_⟩
  have wt := h.weight six hx th good (by omega) (by omega) nt
  rw [Fintype.card_fin] at wt
  exact wt

theorem Forces.script {k : ℕ} {A : Fin m → Fin n → ZMod q} (good : Forces k A)
    {b rows p} (h : Script (system A b) rows) (le : size rows ≤ n^k)
    (mem : p ∈ rows) (ne : p ≠ 0) (low : p.totalDegree ≤ 2) : Obstruction k A b := by
  obtain ⟨v,paid,cost⟩ := bill h
  exact good b rows v paid (cost.trans le) p mem ne low

theorem force_law {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) (k a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬Forces k A) ≤
        Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  filter_upwards [tensor_law hκ q m law samples a,room_law k,modulus_sizes hκ hH law]
    with n le room field
  obtain ⟨rp,lg,lt,bd⟩ := room
  apply le_trans _ le
  apply Nat.mul_le_mul_left
  rw [count_eq,count_eq]
  exact Nat.card_le_card_of_injective
    (fun z => ⟨z.val,fun good => z.property (force_of_distance k good field.1 rp lg lt bd)⟩)
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

theorem gap_force {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) (k a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (fun A : Fin (gapSamples n) → Fin n → ZMod (q n) => ¬Forces k A) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) :=
  force_law hκ q gapSamples law gap_law k a

end
end TernaryLWE.Extension
