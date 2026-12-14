import Uniform

/-!
# Multiplication-only proof size at subcubic sample counts

The exceptional event is existence of any right-hand side and any proof
of a nonzero polynomial of degree at most two with multiplication bill
strictly below n⁴ / 640000. See CheapProducts and Paid for the exact
conventions. The probability is a count under the original uniform law.
-/
namespace TernaryLWE.Extension
open Filter
open scoped Classical
noncomputable section

lemma heavy_rare {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) (H a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (Heavy (F:=ZMod (q n)) (m:=m n) (n:=n) H) ≤
        Fintype.card (ArrayM (ZMod (q n)) (m n) n) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (8/κ)
  let C := 125*(32*budget J H+64)
  have cp : (0:ℝ) < C := by unfold C; positivity
  filter_upwards [modulus_sizes hκ hJ law, sample_sizes samples, eventually_ge_atTop 64,
    eventually_ge_atTop a, eventually_ge_atTop (sideFloor (budget J H)*4),
    eventually_ge_atTop (sideFloor (budget J H)^2*(32*(H+1))),
    eventually_ge_atTop ((2^32)^J+1),
    samples.2.eventually_lt_const (show (0:ℝ) < 1/C by positivity)]
    with n large bounds hn ha hf hg hq frac
  have big : 2^32 ≤ q n := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le J
    have := Nat.le_self_pow (by decide : 4 ≠ 0) n
    omega
  have ratio : C*m n ≤ n^3 := by
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h := (div_lt_div_iff₀ (pow_pos np 3) cp).mp frac
    rw [mul_comm,one_mul] at h
    exact_mod_cast h.le
  have hi : m n + 1 ≤ n^4 := (show m n + 1 ≤ n^3 by omega).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  exact heavy_bound _ hn (by rw [ZMod.card]; exact big)
    (by rw [ZMod.card]; exact large.2) hi ha ((Nat.le_div_iff_mul_le (by decide)).mpr hf)
    hg ratio

/-- No degree cap, no charge for inputs or linear combinations.
The bound is simultaneous for all offsets and all nonzero targets of
degree at most two. The coefficient 640000 is a convenient upper bound
on the loss in converting from the disjoint boxes. -/
theorem multiplication_lower {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (CheapProducts (q:=q n) (m:=m n) (n:=n)) ≤
        Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,h⟩ := asymptotic_reduction κ hκ
  filter_upwards [h q m law samples (a+1),heavy_rare hκ q m law samples H (a+1),
    eventually_ge_atTop 2] with n first second hn
  have joint := first.trans (Nat.add_le_add_left second _)
  rw [← two_mul, pow_succ,mul_comm (n^a),mul_assoc] at joint
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact (Nat.mul_le_mul_right _ hn).trans joint

/-- The particular growing sample sequence inside the logarithmic gap. -/
theorem gap_products {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (CheapProducts (q:=q n) (m:=gapSamples n) (n:=n)) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) :=
  multiplication_lower hκ q gapSamples law gap_law a

lemma product_floor {n m q : ℕ} [Fact (Nat.Prime q)]
    {A : Fin m → Fin n → ZMod q} (good : ¬CheapProducts A)
    {b : Fin m → ZMod q} {rows : List (MvPolynomial (Fin n) (ZMod q))} {v : ℕ}
    (valid : Paid (system A b) rows v) {p : MvPolynomial (Fin n) (ZMod q)}
    (mem : p ∈ rows) (nz : p ≠ 0) (deg : p.totalDegree ≤ 2) :
    n^4 ≤ 640000 * v :=
  le_of_not_gt (fun cheap => good ⟨b,rows,v,valid,cheap,p,mem,nz,deg⟩)

theorem script_floor {n m q : ℕ} [Fact (Nat.Prime q)]
    {A : Fin m → Fin n → ZMod q} (good : ¬CheapProducts A)
    {b : Fin m → ZMod q} {rows : List (MvPolynomial (Fin n) (ZMod q))}
    (valid : Script (system A b) rows) {p : MvPolynomial (Fin n) (ZMod q)}
    (mem : p ∈ rows) (nz : p ≠ 0) (deg : p.totalDegree ≤ 2) :
    n^4 ≤ 640000 * size rows := by
  obtain ⟨_,paid,le⟩ := bill valid
  exact (product_floor good paid mem nz deg).trans (Nat.mul_le_mul_left _ le)

end
end TernaryLWE.Extension
