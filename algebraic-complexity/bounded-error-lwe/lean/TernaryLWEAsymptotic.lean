import TernaryLWERoots

/-! The growing ternary-error LWE bounds. The row event is uniform in
the entire right-hand side. All probabilities use cardinalities. -/
namespace TernaryLWE
open Filter Topology
noncomputable section

def ModulusLaw (κ : ℝ) (q : ℕ → ℕ) :=
  Tendsto (fun n : ℕ => Real.log (q n : ℝ) / Real.log n) atTop (𝓝 κ)

def SampleLaw (m : ℕ → ℕ) :=
  Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop atTop ∧
  Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)^3) atTop (𝓝 0)

def FailureBound (q : ℕ) [Fact (Nat.Prime q)] (n m D a : ℕ) : Prop :=
  n^a * count (fun A : Fin m → Fin n → ZMod q => ¬Bounds A D) ≤
    Fintype.card (Fin m → Fin n → ZMod q)

variable {m q : ℕ → ℕ} {κ : ℝ} {H : ℕ}

theorem sample_sizes (law : SampleLaw m) :
    ∀ᶠ n in atTop, 4*n ≤ m n ∧ m n + n ≤ n^3 := by
  filter_upwards [eventually_ge_atTop 2, law.1.eventually (eventually_ge_atTop 4),
    law.2.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with n hn lo hi
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lower : 4*n ≤ m n := by exact_mod_cast (le_div_iff₀ np).mp lo
  have upper : 2*m n < n^3 := by
    have := (div_lt_iff₀ (pow_pos np 3)).mp hi
    exact_mod_cast (show 2*(m n:ℝ) < (n:ℝ)^3 by linarith)
  omega

theorem modulus_sizes (hκ : 0 < κ) (hh : 8/κ < (H : ℝ)) (law : ModulusLaw κ q)
    [∀ n, Fact (Nat.Prime (q n))] :
    ∀ᶠ n in atTop, 25 ≤ q n ∧ n^4 ≤ q n ^ H := by
  have h : 0 < (H : ℝ) := lt_trans (by positivity) hh
  have scale : 4 ≤ (H : ℝ)*(κ/2) := by
    have := (div_lt_iff₀ hκ).mp hh
    linarith
  filter_upwards [eventually_ge_atTop (25^H+2),eventually_ge_atTop 2,
    law.eventually_const_le (show κ/2 < κ by linarith)] with n hn hn2 near
  have big : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have np := Real.log_pos big
  have qp : (0 : ℝ) < q n := by exact_mod_cast (Fact.out (p := Nat.Prime (q n))).pos
  have lower : (n : ℝ)^4 ≤ (q n : ℝ)^H := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,Real.log_pow]
    push_cast
    calc
      _ ≤ H*(κ/2)*Real.log n := by gcongr
      _ = H*(κ/2*Real.log n) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ np).mp near) h.le
  have bound : n^4 ≤ q n ^ H := by exact_mod_cast lower
  refine ⟨?_,bound⟩
  by_contra! hsmall
  have := Nat.pow_le_pow_left hsmall.le H
  have := Nat.le_self_pow (by decide : 4 ≠ 0) n
  omega

theorem cutoff_grows (hh : H ≠ 0) (law : SampleLaw m) :
    Tendsto (fun n => cutoff (constant H) n (m n)) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  let R : ℝ := 4 * (slack H : ℝ) * ((a : ℝ)+1)
  have sp := slack_pos hh
  have rp : 0 < R := by unfold R; positivity
  filter_upwards [sample_sizes law,eventually_ge_atTop 1,
    law.2.eventually_lt_const (show 0 < 1 / R^9 by positivity)] with n sizes hn hi
  have mp : (0 : ℝ) < m n := by
    have := sizes.1
    exact_mod_cast (show 0 < m n by omega)
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have eq : R^9 ≤ (n:ℝ)^3 / (m n : ℝ) := by
    have h := (div_lt_div_iff₀ (pow_pos np 3) (pow_pos rp 9)).mp hi
    exact (le_div_iff₀ mp).mpr (by linarith)
  have le : R ≤ root 9 ((n:ℝ)^3) (m n) := by
    unfold root
    rw [← pow_le_pow_iff_left₀ rp.le (by positivity) (by decide : 9 ≠ 0),
      Real.rpow_inv_natCast_pow (by positivity) (by decide : 9 ≠ 0)]
    exact eq
  apply Nat.le_floor
  unfold constant
  apply (le_inv_mul_iff₀ (by positivity)).mpr
  apply le_max_of_le_right
  apply le_max_of_le_left
  exact le_trans (by unfold R; gcongr; linarith) le

/-- A single positive constant works for every sequence with the given
modulus exponent. At the specified floor, D tends to infinity and the
failure probability is eventually at most n⁻ᴰ. -/
theorem asymptotic_bounds (κ : ℝ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))],
      ModulusLaw κ q → SampleLaw m →
      let D := fun n => cutoff c n (m n)
      Tendsto D atTop atTop ∧
      (∀ᶠ n in atTop, FailureBound (q n) n (m n) (D n) (D n)) ∧
      (∀ a : ℕ, ∀ᶠ n in atTop, FailureBound (q n) n (m n) (D n) a) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  have hh : H ≠ 0 := by
    have h : (0 : ℝ) < H := lt_trans (by positivity) hH
    exact_mod_cast h.ne'
  refine ⟨constant H,constant_pos hh,?_⟩
  intro q m _ hq hm D
  have grows : Tendsto D atTop atTop := cutoff_grows hh hm
  have strong : ∀ᶠ n in atTop, FailureBound (q n) n (m n) (D n) (D n) := by
    filter_upwards [modulus_sizes hκ hH hq,sample_sizes hm,
      eventually_ge_atTop 64,grows.eventually (eventually_ge_atTop 5)] with n qlaw samples hn hd
    exact growing_bounds hn hd hh qlaw.1 qlaw.2 samples.1 samples.2
      (cutoff_scale hn (by have := samples.1; omega) hh)
  refine ⟨grows,strong,fun a => ?_⟩
  filter_upwards [strong,grows.eventually (eventually_ge_atTop a),eventually_ge_atTop 1]
    with n bound ha hn
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn ha)).trans bound

end
end TernaryLWE
