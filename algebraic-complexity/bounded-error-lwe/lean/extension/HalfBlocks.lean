import TripleBridge

/-! The original law on disjoint halves, with the original dimension n
still used in the probability estimate. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}

open Filter First

variable {q n m : ℕ} [Fact (Nat.Prime q)]

def part (A : Fin m → Fin n → ZMod q) (e : Fin (n/2) ↪ Fin n) :=
  fun i j => A i (e j)

def twoBlocks (A : Fin m → Fin n → ZMod q) :=
  ∃ e f : Fin (n/2) ↪ Fin n, (∀ i j, e i ≠ f j) ∧
    TensorGood (part A e) ∧ TensorGood (part A f)

lemma split_count {a : ℕ} (e : Fin (n/2) ↪ Fin n)
    (bound : a * count (fun A : Fin m → Fin (n/2) → ZMod q => ¬ TensorGood A) ≤
      Fintype.card (Fin m → Fin (n/2) → ZMod q)) :
    a * count (fun A : Fin m → Fin n → ZMod q => ¬ TensorGood (part A e)) ≤
      Fintype.card (Fin m → Fin n → ZMod q) := by
  let flip := (flipEquiv (Fin m) (Fin n) (ZMod q)).trans
    ((splitOff e).trans ((Equiv.prodCongr (flipEquiv (Fin (n/2)) (Fin m) (ZMod q))
      (Equiv.refl _)).trans (Equiv.prodComm _ _)))
  let fail := fun A : Fin m → Fin (n/2) → ZMod q => ¬TensorGood A
  exact change_count flip (fun z => fail z.2) _
    (product_est (fun _ => fail) _ (fun _ => bound)) (fun _ bad => bad)

lemma both_count {a : ℕ} (bound :
    (2*a) * count (fun A : Fin m → Fin (n/2) → ZMod q => ¬TensorGood A) ≤
      Fintype.card (Fin m → Fin (n/2) → ZMod q)) :
    a * count (fun A : Fin m → Fin n → ZMod q => ¬twoBlocks A) ≤
      Fintype.card (Fin m → Fin n → ZMod q) := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 2 × Fin (n/2)) ≤ Fintype.card (Fin n) by
      simp only [Fintype.card_prod,Fintype.card_fin]; omega)
  let f (i : Fin 2) : Fin (n/2) ↪ Fin n :=
    ⟨fun j => g (i,j),fun _ _ h => congrArg (@Prod.snd (Fin 2) (Fin (n/2))) (g.injective h)⟩
  have sep (i j) : f 0 i ≠ f 1 j := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst (g.injective h))
  have est := union_est (fun A : Fin m → Fin n → ZMod q => ¬twoBlocks A)
    (fun i A => ¬TensorGood (part A (f i))) _ _ (by
      intro A bad
      by_contra! h
      exact bad ⟨f 0,f 1,sep,h 0,h 1⟩) (fun i => split_count (f i) bound)
  rw [Fintype.card_fin,mul_assoc] at est
  exact Nat.le_of_mul_le_mul_left est (by decide)

theorem blocks_law {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬twoBlocks A) ≤
        Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  let C := 125*(32*budget H H+64)
  have cp : (0:ℝ) < 1 / (27*C:ℕ) := by unfold C; positivity
  filter_upwards [modulus_sizes hκ hH law,sample_sizes samples,eventually_ge_atTop 128,
    eventually_ge_atTop (2*(32*(H+1))),eventually_ge_atTop (2*(32*(H*(a+1)+1))),
    eventually_ge_atTop ((2^32)^H+1),eventually_ge_atTop (8*3^a),eventually_ge_atTop (2*(a+1)),
    eventually_ge_atTop (8*sideFloor (budget H H)),
    eventually_ge_atTop (2*(sideFloor (budget H H)^2*(32*(H+1)))),
    samples.2.eventually_lt_const cp] with n large bounds hn hr room hq high ha hf hg frac
  let d := n/2
  have dn : n ≤ 3*d := by unfold d; omega
  have big : 2^32 ≤ q n := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le H
    have := Nat.le_self_pow (by decide : 4 ≠ 0) n
    omega
  have ratio : C*m n ≤ d^3 := by
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h := (div_lt_div_iff₀ (pow_pos np 3) (by positivity : 0 < ((27*C:ℕ):ℝ))).mp frac
    rw [mul_comm,one_mul] at h
    have hh : 27*C*m n < n^3 := by exact_mod_cast h
    have := Nat.pow_le_pow_left dn 3
    rw [mul_pow] at this
    rw [mul_assoc] at hh
    omega
  have md : m n ≤ d^3 := (Nat.le_mul_of_pos_left _ (by unfold C; positivity)).trans ratio
  have hi : m n + 1 ≤ d^4 := by
    have le := Nat.mul_le_mul_right (d^3) (show 2 ≤ d by unfold d; omega)
    rw [← pow_succ'] at le
    have dp : 0 < d := by unfold d; omega
    have : 0 < d^3 := by positivity
    change 2*d^3 ≤ d^4 at le
    omega
  have lab := (Nat.pow_le_pow_left (Nat.div_le_self n 2) 4).trans large.2
  have first := small_bad_count (H:=H) (a:=a+1) (by omega) big lab md (by omega)
  have second := heavy_bound (ZMod (q n)) (H:=H) (J:=H) (a:=a+1)
    (by unfold d; omega) (by rw [ZMod.card]; exact big) (by rw [ZMod.card]; exact lab)
    hi (by unfold d; omega) (by unfold d; omega) (by unfold d; omega) ratio
  have le : count (fun A : Fin (m n) → Fin d → ZMod (q n) => ¬TensorGood A) ≤
      count (bad (F:=ZMod (q n)) (m:=m n) (n:=d) (thin H d) (d/8)) +
      count (Heavy (F:=ZMod (q n)) (m:=m n) (n:=d) H) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases ok : bad (thin H d) (d/8) A
    · simp [ok]; split_ifs <;> omega
    by_cases h : Heavy H A
    · simp [h]; split_ifs <;> omega
    have good := tensor_good (by unfold d; omega) (by unfold d; omega) ok h
    simp [good]
  have joint := Nat.mul_le_mul_left (d^(a+1)) le
  rw [mul_add] at joint
  have total := joint.trans (Nat.add_le_add first second)
  rw [← two_mul] at total
  have pay : 2*(2*n^a) ≤ d^(a+1) := by
    rw [← mul_assoc,pow_succ']
    have p := Nat.pow_le_pow_left dn a
    rw [mul_pow] at p
    have b : 4*3^a ≤ d := by unfold d; omega
    exact (Nat.mul_le_mul_left 4 p).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ b)
  apply both_count
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ pay).trans total

end
end TernaryLWE.Extension.Homogeneous
