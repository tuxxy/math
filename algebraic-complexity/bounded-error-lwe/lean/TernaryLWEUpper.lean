import TernaryLWEShortScript

/-!
# The cubic sample scale for ternary-error LWE

See `TernaryLWE.asymptotic_sandwich` for the two sides. The row law is
uniform over the original matrix on both sides. A fixed positive excess
above the number of cubic monomials suffices for explicit degree-four
proofs simultaneously for every right-hand side.
-/
namespace TernaryLWE
open MvPolynomial SemaevLastFall Filter
open scoped Classical
noncomputable section

namespace Four
variable {n m q H k a : ℕ}

theorem dimension_formula (n : ℕ) : 6 * dimension n = n * (n+1) * (n+2) := by
  unfold dimension
  have h := Nat.descFactorial_eq_factorial_mul_choose (n+2) 3
  rw [← show Nat.factorial 3 = 6 by decide, ← h]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,
    Nat.add_sub_cancel,Nat.sub_zero]
  rw [show n+2-1 = n+1 by omega]
  ring

theorem dimension_large (h : 6*k ≤ n) : k*n ≤ dimension n := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6)
  rw [dimension_formula,← mul_assoc]
  exact (Nat.mul_le_mul_right _ h).trans (by nlinarith [Nat.zero_le (n^3)])

theorem span_error (ha : 1 ≤ a) (hn : 64 ≤ n) (hq : 25 ≤ q) (lab : n^4 ≤ q^H)
    (cap : H*a ≤ n) (ratio : (k+1)*dimension n ≤ k*m)
    (room : (2*(k+1))*n ≤ m) (large : 3^(2*(k+1)) ≤ q) :
    2 * n^a * (q^dimension n * 3^m) ≤ q^m := by
  have h1 : 2 * n^a ≤ q^n := by
    calc
      _ ≤ n * n^a := by gcongr; omega
      _ = n^(1+a) := by rw [pow_add,pow_one]
      _ ≤ n^(4*a) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (n^4)^a := pow_mul n 4 a
      _ ≤ (q^H)^a := by gcongr
      _ = q^(H*a) := (pow_mul ..).symm
      _ ≤ q^n := Nat.pow_le_pow_right (by omega) cap
  apply (Nat.pow_le_pow_iff_left (by omega : 2*(k+1) ≠ 0)).mp
  have exponent : (n+dimension n)*(2*(k+1))+m ≤ m*(2*(k+1)) := by
    nlinarith
  calc
    _ ≤ (q^n * (q^dimension n * 3^m))^(2*(k+1)) := by gcongr
    _ = q^((n+dimension n)*(2*(k+1))) * (3^(2*(k+1)))^m := by
      rw [← mul_assoc,← pow_add,mul_pow,← pow_mul,← pow_mul,← pow_mul,
        mul_comm m (2*(k+1))]
    _ ≤ q^((n+dimension n)*(2*(k+1))) * q^m := by gcongr
    _ ≤ _ := by
      rw [← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by omega) exponent

variable [Fact (Nat.Prime q)]

def HasProof (A : Fin m → Fin n → ZMod q) (b : Fin m → ZMod q)
    (p : MvPolynomial (Fin n) (ZMod q)) : Prop :=
  p ∈ cappedSpace (system A b) 4 ∧
  ∃ ys, Script (system A b) ys ∧ Fits 4 ys ∧ p ∈ ys ∧ size ys ≤ scriptBound n 4

structure Upper (A : Fin m → Fin n → ZMod q) : Prop where
  refute : ∀ b, (∀ x, ¬solves A b x) → HasProof A b 1
  recover : ∀ s e, (∀ i, e i ∈ ternary (ZMod q)) →
    let b := offsets A s e
    solves A b s ∧ (∀ x, solves A b x → x = s) ∧ ∀ j, HasProof A b (X j - C (s j))

theorem upper_of_span {A : Fin m → Fin n → ZMod q} (hq : 6 < q)
    (full : Spans A) (clean : ¬Collision A) : Upper A := by
  have two : (2 : ZMod q) ≠ 0 := by
    exact_mod_cast (show ((2 : ℕ) : ZMod q) ≠ 0 from
      (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have six : (6 : ZMod q) ≠ 0 := by
    exact_mod_cast (show ((6 : ℕ) : ZMod q) ≠ 0 from
      (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hq))
  refine ⟨?_,?_⟩
  · intro b empty
    have mem := refutation two clean (reduces_of_span six full b) empty
    exact ⟨mem,compress one_ne_zero mem⟩
  intro s e he b
  have unique := unique_planted A clean s e he
  refine ⟨planted_solves _ _ _ he,unique,fun j => ?_⟩
  have mem := coordinate two clean (reduces_of_span six full b) s unique j
  have nz : (X j - C (s j) : MvPolynomial (Fin n) (ZMod q)) ≠ 0 := by
    intro h
    have := congrArg MvPolynomial.totalDegree (sub_eq_zero.mp h)
    simp at this
  exact ⟨mem,compress nz mem⟩

theorem upper_count (hq : 6 < q) :
    q^m * count (fun A : Fin m → Fin n → ZMod q => ¬Upper A) ≤
    (q^dimension n * 3^m + (q^n-1)*5^m)*Fintype.card (Fin m → Fin n → ZMod q) := by
  have cases : count (fun A : Fin m → Fin n → ZMod q => ¬Upper A) ≤
      count (fun A : Fin m → Fin n → ZMod q => ¬Spans A) +
        count (fun A : Fin m → Fin n → ZMod q => Collision A) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases h : Spans A
    · by_cases c : Collision A
      · simp [c]; split_ifs <;> omega
      simp [upper_of_span hq h c]
    simp [h]; split_ifs <;> omega
  have first := span_count (F := ZMod q) (m := m) (n := n)
  have last := collision_count (F := ZMod q) (ι := Fin m) (σ := Fin n)
  simp only [ZMod.card,Fintype.card_fin] at first last
  apply (Nat.mul_le_mul_left _ cases).trans
  rw [Nat.mul_add,Nat.add_mul]
  apply Nat.add_le_add first
  rw [mul_comm (q^m),mul_assoc, mul_comm (5^m)]
  exact last


theorem upper_finite (hn : 64 ≤ n) (ha : 5 ≤ a) (hk : 0 < k)
    (hq : 25 ≤ q) (lab : n^4 ≤ q^H) (cap : H*a ≤ n)
    (ratio : (k+1)*dimension n ≤ k*m) (space : 6*(2*(k+1)) ≤ n)
    (large : 3^(2*(k+1)) ≤ q) :
    n^a * count (fun A : Fin m → Fin n → ZMod q => ¬Upper A) ≤
      Fintype.card (Fin m → Fin n → ZMod q) := by
  have enough : dimension n ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hk
    exact (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans ratio
  have room := (dimension_large space).trans enough
  have rows : 4*n ≤ m := (Nat.mul_le_mul_right _ (by omega : 4 ≤ 2*(k+1))).trans room
  have s := span_error (by omega : 1 ≤ a) hn hq lab cap ratio room large
  have c := collision_error hn ha hq lab rows cap
  have total : n^a * (q^dimension n * 3^m + (q^n-1)*5^m) ≤ q^m := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← mul_assoc, Nat.mul_add,two_mul (q^m)]
    exact Nat.add_le_add s (by rwa [← mul_assoc])
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q^m by positivity)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ (upper_count (m:=m) (n:=n) (q:=q) (by omega))).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ total

end Four

open Four

/-- At every fixed positive fractional excess above binomial(n+2,3),
a single event gives all refutations and planted coordinate proofs. -/
theorem asymptotic_upper {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (k : ℕ) (hk : 0 < k)
    (samples : ∀ᶠ n in atTop, (k+1)*dimension n ≤ k*m n) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬Upper A) ≤
        Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  filter_upwards [modulus_sizes hκ hH law,samples,eventually_ge_atTop 64,
    eventually_ge_atTop (6*(2*(k+1))),eventually_ge_atTop (H*(a+5)),
    eventually_ge_atTop ((3^(2*(k+1)))^H)] with n field sample hn space cap big
  have hnz : H ≠ 0 := by
    have := lt_trans (show 0 < 8/κ by positivity) hH
    exact_mod_cast this.ne'
  have large := (Nat.pow_le_pow_iff_left hnz).mp
    (big.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) n).trans field.2))
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < n)
    (by omega : a ≤ a+5))).trans
      (upper_finite hn (by omega : 5 ≤ a+5) hk field.1 field.2 cap sample space large)

/-- The lower and upper sample sequences necessarily differ. The law of each
matrix entry, modulus sequence, variables, and proof calculus agree. -/
theorem asymptotic_sandwich (κ : ℝ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q small large : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))],
      ModulusLaw κ q → SampleLaw small →
      ∀ k : ℕ, 0 < k → (∀ᶠ n in atTop, (k+1)*dimension n ≤ k*large n) →
      let D := fun n => cutoff c n (small n)
      Tendsto D atTop atTop ∧ ∀ a : ℕ, ∀ᶠ n in atTop,
        FailureBound (q n) n (small n) (D n) a ∧
        n^a * count (fun A : Fin (large n) → Fin n → ZMod (q n) => ¬Upper A) ≤
          Fintype.card (Fin (large n) → Fin n → ZMod (q n)) := by
  obtain ⟨c,hc,lower⟩ := asymptotic_bounds κ hκ
  refine ⟨c,hc,?_⟩
  intro q small large inst law lo k hk hi D
  obtain ⟨grows,_,bad⟩ := lower q small law lo
  exact ⟨grows,fun a => (bad a).and (asymptotic_upper hκ q large law k hk hi a)⟩

/-- A concrete polynomial envelope for the size convention of Script. -/
theorem degree_four_size (n : ℕ) : scriptBound n 4 ≤ 625 * (n+5)^12 := by
  let t := (n+5)^4
  have pos : 1 ≤ t := by unfold t; exact Nat.one_le_pow _ _ (by omega)
  change ((5*t+2)*(5*t)+5*t+1)*(5*t) ≤ 625*(n+5)^12
  calc
    _ ≤ ((5*t+2*t)*(5*t)+5*t^2+t^2)*(5*t) := by
      have sq : t ≤ t^2 := Nat.le_self_pow (by decide) _
      gcongr <;> omega
    _ = 205 * (n+5)^12 := by unfold t; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- In particular, n³ samples suffice for every permitted sequence of primes. -/
theorem cubic_samples {κ : ℝ} (hκ : 0 < κ)
    (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (fun A : Fin (n^3) → Fin n → ZMod (q n) => ¬Upper A) ≤
        Fintype.card (Fin (n^3) → Fin n → ZMod (q n)) := by
  apply asymptotic_upper hκ q (fun n => n^3) law 1 (by decide) _ a
  filter_upwards [eventually_ge_atTop 2] with n hn
  have a1 : (n+1)*(n+2) ≤ 3*n^2 := by nlinarith
  have e := dimension_formula n
  have mul := Nat.mul_le_mul_left n a1
  nlinarith

end
end TernaryLWE

