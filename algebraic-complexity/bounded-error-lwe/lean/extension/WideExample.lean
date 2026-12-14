import WideIntervals

/-! The concrete five-error example. Both the ceiling in the sample
count and the floor in the degree cutoff are included in the estimates. -/
namespace TernaryLWE.Extension.Wide
open MvPolynomial SemaevLastFall TernaryLWEProofSize Filter Topology
open scoped Classical
noncomputable section

def fiveSamples (n : ℕ) : ℕ := ⌈(n : ℝ) * Real.log n⌉₊

def fiveRate (n : ℕ) : ℝ :=
  (n : ℝ) ^ (2/7 : ℝ) / Real.log n ^ (3/7 : ℝ)

theorem five_sample_law : SampleLaw fiveSamples := by
  constructor
  · have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hlog.eventually (eventually_ge_atTop b),
      eventually_ge_atTop 1] with n hn pos
    have np : 0 < (n : ℝ) := by exact_mod_cast pos
    apply (le_div_iff₀ np).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hn np.le).trans (Nat.le_ceil _)
  · have h : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
    filter_upwards [eventually_ge_atTop 2] with n hn
    have big : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have np : (0:ℝ) < n := by linarith
    have lp := Real.log_pos big
    have hi := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)*Real.log n by positivity)
    have le : (fiveSamples n:ℝ) ≤ (n:ℝ)^2 := by
      unfold fiveSamples
      nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos np) np.le]
    rw [div_le_div_iff₀ (by positivity) np]
    nlinarith [mul_le_mul_of_nonneg_right le np.le]

/-- Comparison with the third root in the verified cutoff. -/
theorem five_rate_le {n : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ Real.log n) :
    fiveRate n / 2 ≤ magnitude n (fiveSamples n) := by
  have big : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have np : (0:ℝ) < n := by linarith
  have lp := Real.log_pos big
  have low : (n:ℝ) * Real.log n ≤ fiveSamples n := Nat.le_ceil _
  have mp : (0:ℝ) < fiveSamples n := lt_of_lt_of_le (by positivity) low
  have hi : (fiveSamples n:ℝ) ≤ 2 * n * Real.log n := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)*Real.log n by positivity)
    unfold fiveSamples
    nlinarith
  refine le_max_of_le_right (le_max_of_le_right ?_)
  unfold fiveRate root
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 7 ≠ 0),
    Real.rpow_inv_natCast_pow (by positivity) (by decide : 7 ≠ 0),
    div_pow, div_pow, ← Real.rpow_mul_natCast np.le, ← Real.rpow_mul_natCast lp.le]
  norm_num
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((n:ℝ)^2 / Real.log n ^ 3 / 128) *
        (2 * n * Real.log n * Real.log n ^ 2) := by gcongr
    _ = (n:ℝ)^3 / 64 := by field_simp; ring
    _ ≤ _ := by linarith [pow_pos np 3]

/-- The factor 16 pays for the two roundings and the support threshold. -/
theorem five_price {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n)
    (hl : 1 ≤ Real.log n) (hd : 12 ≤ cutoff c n (fiveSamples n)) :
    Real.exp (c * Real.log 2 / 16 * fiveRate n) ≤
      ((2 ^ ((cutoff c n (fiveSamples n) + 1) / 2 - 3) : ℕ) : ℝ) := by
  let D := cutoff c n (fiveSamples n)
  let t := (D+1)/2-3
  have h : D + 1 ≤ 8*t := by unfold t; change 12 ≤ D at hd; omega
  have h' : (D:ℝ) + 1 ≤ 8*(t:ℝ) := by exact_mod_cast h
  have hf : c * magnitude n (fiveSamples n) < (D:ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have le : c * fiveRate n / 16 ≤ (t:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left (five_rate_le hn hl) hc.le]
  calc
    _ ≤ Real.exp ((t:ℝ) * Real.log 2) := by
      rw [Real.exp_le_exp]
      convert mul_le_mul_of_nonneg_right le (Real.log_pos (by norm_num : (1:ℝ)<2)).le using 1
      ring
    _ = ((2 ^ t : ℕ) : ℝ) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
      push_cast
      rfl

variable {q n : ℕ} [Fact (Nat.Prime q)]

/-- One event for all ternary secrets and all noise vectors in the
image of the five integers from -2 to 2. Proofs may have any degree. -/
def FiveErrors (c : ℝ) (A : Fin (fiveSamples n) → Fin n → ZMod q) : Prop :=
  ∀ (x : Fin n → ZMod q) (e : Fin (fiveSamples n) → ZMod q),
    (∀ j, x j ∈ ternary (ZMod q)) → (∀ i, e i ∈ alphabet (ZMod q) 2) →
    let b := offsets A x e
    let E := fun _ : Fin (fiveSamples n) => alphabet (ZMod q) 2
    let S := fun _ : Fin n => ternary (ZMod q)
    Allowed A b E S x ∧ (∀ y, Allowed A b E S y → y = x) ∧
      ∀ j, (∃ ys, Script (system A b E S) ys ∧ X j - C (x j) ∈ ys) ∧
        ∀ ys, Script (system A b E S) ys → X j - C (x j) ∈ ys →
          Real.exp (c * fiveRate n) ≤ (size ys : ℝ)

theorem five_of_bounded {c : ℝ} (hc : 0 < c) (hn : 2 ≤ n) (hl : 1 ≤ Real.log n)
    (hd : 12 ≤ cutoff c n (fiveSamples n))
    {A : Fin (fiveSamples n) → Fin n → ZMod q}
    (good : Bounded 2 (cutoff c n (fiveSamples n)) A) :
    FiveErrors (c * Real.log 2 / 16) A := by
  intro x e hx he
  obtain ⟨sol,uniq,targets⟩ :=
    (good.2 (fun _ => alphabet (ZMod q) 2) (fun _ => ternary (ZMod q))
      (fun _ => has_ternary (by decide)) (fun _ => Finset.Subset.refl _)
      (fun _ => Finset.Subset.refl _)).2 x e hx he
  refine ⟨sol, uniq, fun j => ⟨(targets j).2.2.1, ?_⟩⟩
  intro ys proof mem
  exact (five_price hc hn hl hd).trans
    (Nat.cast_le.mpr ((targets j).2.2.2 ys proof mem))

/-- The stretched-exponential size bound at exactly ⌈n log n⌉ rows. -/
theorem five_error_example (κ : ℝ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))],
      ModulusLaw κ q → ∀ a : ℕ, ∀ᶠ n in atTop,
        n^a * count (fun A : Fin (fiveSamples n) → Fin n → ZMod (q n) =>
          ¬FiveErrors c A) ≤ Fintype.card (Fin (fiveSamples n) → Fin n → ZMod (q n)) := by
  obtain ⟨c,hc,law⟩ := bounded_errors κ hκ
  have log2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨c * Real.log 2 / 16, by positivity, ?_⟩
  intro q inst hq a
  obtain ⟨grow,bound⟩ := law q fiveSamples hq five_sample_law
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  have pos : 0 < H := by exact_mod_cast (lt_trans (by positivity : 0 < 8/κ) hH)
  have lg : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [bound 2 (by decide) a, grow.eventually (eventually_ge_atTop 12),
    lg.eventually (eventually_ge_atTop 1), modulus_sizes hκ hH hq,
    eventually_ge_atTop (81^H), eventually_ge_atTop 2] with n pay hd hl big hn hn2
  have radius : (4*2+1)^2 ≤ q n ^ (2-1) := by
    rw [show 2-1=1 by decide, pow_one]
    exact (Nat.pow_le_pow_iff_left pos.ne').mp
      (hn.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) n).trans big.2))
  apply le_trans _ (pay 2 (by decide) radius)
  apply Nat.mul_le_mul_left
  rw [count_eq, count_eq]
  exact Nat.card_le_card_of_injective (fun v =>
    ⟨v.val,fun h => v.property (five_of_bounded hc hn2 hl hd h)⟩)
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

end
end TernaryLWE.Extension.Wide
