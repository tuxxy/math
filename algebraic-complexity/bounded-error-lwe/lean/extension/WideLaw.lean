import WideTargets

/-! Joint high probability over the original uniform matrix. The
difference set W is fixed before sampling. The secret, realized
errors and all alphabets covered by W may then be chosen freely. -/
namespace TernaryLWE.Extension.Wide
open MvPolynomial SemaevLastFall TernaryLWEProofSize
open scoped Classical
noncomputable section

variable {F σ τ ι : Type} [Field F] [Fintype σ] [Fintype τ]


open Filter
variable {q n m r D H : ℕ} [Fact (Nat.Prime q)]

lemma clean_count (W : Finset (ZMod q)) (hn : 64 ≤ n) (hd : 5 ≤ D)
    (hq : 25 ≤ q) (lab : n^4 ≤ q^H) (cap : H*D ≤ n) (hr : 0 < r)
    (large : 2*r*n ≤ m) (small : W.card^r ≤ q^(r-1)) :
    n^D * count (CollisionWide (σ:=Fin n) (ι:=Fin m) W) ≤
      Fintype.card (Fin m → Fin n → ZMod q) := by
  let N := Fintype.card (Fin m → Fin n → ZMod q)
  have col := collision_count (σ:=Fin n) (ι:=Fin m) W
  simp only [ZMod.card,Fintype.card_fin] at col
  have pay := price hn hd hq lab cap hr large small
  have low : n^D * (q^n-1) * W.card^m ≤ q^m := by
    apply le_trans _ pay
    gcongr
    exact Nat.le_mul_of_pos_left _ (by decide)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^m by positivity)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ col).trans
  change n^D * ((q^n-1)*(N*W.card^m)) ≤ N*q^m
  apply le_trans _ (Nat.mul_le_mul_left N low)
  exact le_of_eq (by ring)

def Joint (W : Finset (ZMod q)) (D : ℕ) (A : Fin m → Fin n → ZMod q) : Prop :=
  Guarantees A D ∧ ¬CollisionWide W A

theorem joint_asymptotic (κ : ℝ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))],
      ModulusLaw κ q → SampleLaw m →
      let D := fun n => cutoff c n (m n)
      Tendsto D atTop atTop ∧ ∀ (r : ℕ), 0 < r → ∀ a : ℕ,
      ∀ᶠ n in atTop, ∀ W : Finset (ZMod (q n)), W.card^r ≤ q n ^ (r-1) →
        n^a * count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬Joint W (D n) A) ≤
          Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  have hh : H ≠ 0 := by
    have h : (0:ℝ) < H := lt_trans (by positivity) hH
    exact_mod_cast h.ne'
  refine ⟨constant H,constant_pos hh,?_⟩
  intro q m _ hq hm D
  have grows : Tendsto D atTop atTop := cutoff_grows hh hm
  refine ⟨grows,?_⟩
  intro r hr a
  filter_upwards [modulus_sizes hκ hH hq,sample_sizes hm,
    eventually_ge_atTop 64,grows.eventually (eventually_ge_atTop 5),
    grows.eventually (eventually_ge_atTop (a+1)),
    hm.1.eventually (eventually_ge_atTop ((2*r:ℕ):ℝ))]
    with n qlaw samples hn hd high many
  intro W small
  have lo : 2*r*n ≤ m n := by
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact_mod_cast (le_div_iff₀ np).mp many
  have scale : Scale n (m n) (D n) H := cutoff_scale hn (by have := samples.1; omega) hh
  have good := wide_growing hn hd hh qlaw.1 qlaw.2 samples.1 samples.2 scale
  have clean := clean_count W hn hd qlaw.1 qlaw.2 (scale_cap hn hd hh scale) hr lo small
  have sub : count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬Joint W (D n) A) ≤
      count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬Guarantees A (D n)) +
      count (CollisionWide (σ:=Fin n) (ι:=Fin (m n)) W) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    unfold Joint
    split_ifs <;> first | omega | tauto
  have pay : 2*n^a ≤ n^(D n) := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (by omega : 2 ≤ n)).trans
      ((pow_succ n a).symm.le.trans (Nat.pow_le_pow_right (by omega) high))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← mul_assoc, two_mul (Fintype.card _)]
  exact (Nat.mul_le_mul pay sub).trans (by rw [mul_add]; exact Nat.add_le_add good clean)

end
end TernaryLWE.Extension.Wide
