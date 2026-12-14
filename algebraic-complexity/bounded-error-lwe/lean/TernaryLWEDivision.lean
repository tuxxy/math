import TernaryLWEBlocks

/-! Division by a cube along a private direction. We use functions on
the full finite grid so that interpolation is exact. A power wrapping
past q lands in one of degrees 1, 2, 3. -/
namespace TernaryLWE
open MvPolynomial
noncomputable section

variable {F σ : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype σ]

def axis (a : σ → F) := values (form a)

def line (a v x : σ → F) (t : F) : σ → F :=
  x + (t - axis a x) • v

def FixedOn (a v : σ → F) (h : Fn σ F) : Prop := ∀ x t, h (line a v x t) = h x

omit [Fintype F] [DecidableEq F] in
theorem axis_line (a b v x : σ → F) (t : F) :
    axis b (line a v x t) = axis b x + (t-axis a x) * axis b v := by
  simp only [axis, line, values_at, form, map_sum, map_mul, eval_C, eval_X, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def modes (a v : σ → F) (k : ℕ) : Submodule F (Fn σ F) :=
  Submodule.span F {u | ∃ (h : Fn σ F) (d : ℕ), FixedOn a v h ∧ d < Fintype.card F ∧
    h ∈ below (k-d) ∧ u = h * axis a ^ d}

omit [DecidableEq F] in
theorem pure_mode {a v : σ → F} {h : Fn σ F} {d k : ℕ}
    (fix : FixedOn a v h) (hd : d < Fintype.card F) (hdeg : h ∈ below (k-d)) :
    h * axis a ^ d ∈ modes a v k := Submodule.subset_span ⟨h,d,fix,hd,hdeg,rfl⟩

omit [DecidableEq F] in
theorem mul_axis_var {a v : σ → F} (dual : axis a v = 1) (j : σ)
    (k : ℕ) {u : Fn σ F} (hu : u ∈ modes a v k) :
    u * values (X j) ∈ modes a v (k+1) := by
  let z := values (X j - C (v j) * form a)
  have fz : FixedOn a v z := by
    intro x t
    change values _ _ = values _ _
    simp only [values_at, map_sub, map_mul, eval_X, eval_C]
    change line a v x t j - v j * axis a (line a v x t) = x j - v j * axis a x
    rw [axis_line, dual]
    simp only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have dz : z ∈ below 2 := below_values ((totalDegree_sub _ _).trans_lt
    (max_lt (by simp) ((totalDegree_mul _ _).trans_lt (by
      rw [totalDegree_C]
      have := form_degree a
      omega))))
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨h,d,fix,hd,hdeg,rfl⟩
    by_cases small : k ≤ d
    · have hzero : h = 0 := by simpa [below, Nat.sub_eq_zero_of_le small] using hdeg
      simp [hzero]
    have first : (h*z) * axis a ^ d ∈ modes a v (k+1) := by
      apply pure_mode _ hd (below_mul hdeg dz (by omega))
      intro x t
      simp only [Pi.mul_apply, fix x t, fz x t]
    have second : h * axis a ^ (d+1) ∈ modes a v (k+1) := by
      by_cases last : d+1 = Fintype.card F
      · have wrap : axis a ^ (d+1) = axis a ^ 1 := by
          ext x
          rw [last, pow_one, Pi.pow_apply, FiniteField.pow_card]
        rw [wrap]
        apply pure_mode fix Fintype.one_lt_card
        exact below_mono (by omega) hdeg
      exact pure_mode fix (by omega) (by rwa [Nat.add_sub_add_right])
    have Z : z = values (X j) - v j • axis a := by
      ext x; simp [z, axis]
    rw [show h * axis a ^ d * values (X j) =
        (h*z) * axis a ^ d + v j • (h * axis a ^ (d+1)) by
          rw [Z, pow_succ]
          simp only [Algebra.smul_def]
          ring]
    exact Submodule.add_mem _ first (Submodule.smul_mem _ _ second)
  · simp
  · intro x y _ _ hx hy
    rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

omit [DecidableEq F] in
theorem below_modes {a v : σ → F} (dual : axis a v = 1) (k : ℕ) :
    (below k : Submodule F (Fn σ F)) ≤ modes a v k := by
  intro u hu
  rcases mem_below.mp hu with rfl | ⟨p,hp,rfl⟩
  · exact Submodule.zero_mem _
  rw [← support_sum_monomial_coeff p, map_sum]
  apply Submodule.sum_mem
  intro m hm
  have ind : ∀ l, (monomial m (p.coeff m)).totalDegree < l →
      values (monomial m (p.coeff m)) ∈ modes a v l := by
    refine MvPolynomial.induction_on_monomial (motive := fun q : MvPolynomial σ F =>
      ∀ l, q.totalDegree < l → values q ∈ modes a v l) ?_ ?_ _ _
    · intro c l hl
      have fix : FixedOn a v (values (C c)) := by intro x t; simp
      simpa using pure_mode (k := l) (d := 0) fix Fintype.card_pos (by exact below_values hl)
    · intro q j ih l hl
      by_cases z : q = 0
      · simp [z]
      rw [totalDegree_mul_of_isDomain z (X_ne_zero _), totalDegree_X] at hl
      cases l with
      | zero => omega
      | succ l =>
        rw [map_mul]
        exact mul_axis_var dual j l (ih l (by omega))
  exact ind k ((totalDegree_monomial_le _ _).trans_lt ((le_totalDegree hm).trans_lt hp))

def divide (a v : σ → F) : Fn σ F →ₗ[F] Fn σ F where
  toFun p x := ∑ d ∈ Finset.range (Fintype.card F),
    (Lagrange.interpolate Finset.univ id (fun t => p (line a v x t))).coeff (d+3) * axis a x ^ d
  map_add' p r := by
    ext x
    simp only [Pi.add_apply, show (fun t => p (line a v x t) + r (line a v x t)) =
      (fun t => p (line a v x t)) + (fun t => r (line a v x t)) from rfl, map_add,
      Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    ext x
    simp only [RingHom.id_apply, Pi.smul_apply]
    change (∑ d ∈ Finset.range _, (Lagrange.interpolate _ _ (c • (fun t => p (line a v x t)))).coeff
      (d+3) * _) = _
    simp only [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem divide_fixed {a v : σ → F} (p h : Fn σ F) (fix : FixedOn a v h) :
    divide a v (p*h) = divide a v p * h := by
  ext x
  have he : (fun t => (p*h) (line a v x t)) = h x • (fun t => p (line a v x t)) := by
    ext t
    simp [fix x t, mul_comm]
  rw [Pi.mul_apply]
  simp only [divide, LinearMap.coe_mk, AddHom.coe_mk, he, map_smul, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem divide_power {a v : σ → F} (dual : axis a v = 1) (d : ℕ)
    (hd : d < Fintype.card F) :
    divide a v (axis a ^ d) = if 3 ≤ d then axis a ^ (d-3) else 0 := by
  ext x
  have int : Lagrange.interpolate Finset.univ id (fun t => (axis a ^ d) (line a v x t)) =
      Polynomial.X ^ d := by
    symm
    refine Lagrange.eq_interpolate_of_eval_eq _ (fun _ _ _ _ e => e) ?_ ?_
    · simpa using hd
    · intro t _
      simp [axis_line, dual]
  simp only [divide,LinearMap.coe_mk, AddHom.coe_mk,int,Polynomial.coeff_X_pow,ite_mul,
    one_mul,zero_mul]
  split_ifs with h
  · simp_rw [show ∀ i, i+3 = d ↔ i = d-3 from fun i => by omega]
    rw [Finset.sum_ite_eq' _ _ _, ite_eq_left (Finset.mem_range.mpr (by omega)), Pi.pow_apply]
  · apply Finset.sum_eq_zero
    intro i _
    simp [show i+3 ≠ d by omega]



omit [Fintype F] [DecidableEq F] in
theorem axis_pow (a : σ → F) (d : ℕ) : axis a ^ d ∈ below (d+1) := by
  rw [axis, ← map_pow]
  exact below_values ((totalDegree_pow _ d).trans_lt
    ((Nat.mul_le_mul_left d (form_degree a)).trans_lt (by omega)))

omit [Fintype F] [DecidableEq F] in
theorem lead_eq (a : σ → F) : lead a = axis a ^ 3 := by rw [lead, map_pow]; rfl

theorem divide_below {a v : σ → F} (dual : axis a v = 1) {k : ℕ} {u : Fn σ F}
    (hu : u ∈ below k) : divide a v u ∈ below (k-3) := by
  have inc : modes a v k ≤ (below (k-3)).comap (divide a v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h,d,fix,hd,hdeg,rfl⟩
    change divide a v _ ∈ below _
    rw [mul_comm, divide_fixed _ h fix, divide_power dual d hd]
    split_ifs with h3
    · by_cases small : k ≤ d
      · have : h = 0 := by simpa [below, Nat.sub_eq_zero_of_le small] using hdeg
        simp [this]
      exact below_mul (axis_pow _ _) hdeg (by omega)
    simp
  exact inc (below_modes dual k hu)

def singleRem (a : σ → F) (t k : ℕ) : Submodule F (Fn σ F) :=
  below k ⊔ (below (k+1-2*t)).map (LinearMap.mulRight F (axis a ^ (2*t)))

omit [DecidableEq F] in
theorem axis_wrap (a : σ → F) {t : ℕ} (hq : Fintype.card F = 2*t+3) :
    axis a ^ (2*t) * lead a = axis a := by
  rw [lead_eq, ← pow_add, ← hq]
  ext x
  simp [FiniteField.pow_card]

theorem divide_remainder {a v : σ → F} (dual : axis a v = 1) {t k : ℕ}
    (hq : Fintype.card F = 2*t+3)
    {u : Fn σ F} (hu : u ∈ below (k+1)) :
    u - divide a v (u * lead a) ∈ singleRem a t k := by
  let R : Fn σ F →ₗ[F] Fn σ F := LinearMap.id - (divide a v).comp (LinearMap.mulRight F (lead a))
  have inc : modes a v (k+1) ≤ (singleRem a t k).comap R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h,d,fix,hd,hdeg,rfl⟩
    change h * axis a ^ d - divide a v (h * axis a ^ d * lead a) ∈ singleRem a t k
    by_cases small : k+1 ≤ d
    · have : h = 0 := by simpa [below, Nat.sub_eq_zero_of_le small] using hdeg
      simp [this]
    by_cases low : d < 2*t
    · rw [lead_eq, mul_assoc, ← pow_add, mul_comm h (axis a ^ (d+3)), divide_fixed _ h fix,
        divide_power dual _ (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, mul_comm]
      simp
    have split : h * axis a ^ d = h * axis a ^ (d-2*t) * axis a ^ (2*t) := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    have dm : h * axis a ^ (d-2*t) ∈ below (k+1-2*t) :=
      below_mul hdeg (axis_pow _ _) (by omega)
    rw [split, mul_assoc _ (axis a ^ (2*t)), axis_wrap a hq]
    apply Submodule.sub_mem
    · exact Submodule.mem_sup_right ⟨_,dm,rfl⟩
    · have ha : axis a ∈ below 2 := by simpa using axis_pow a 1
      have hh := divide_below dual (below_mul (n := k+3) dm ha (by omega))
      rw [Nat.add_sub_cancel] at hh
      exact Submodule.mem_sup_left hh
  exact inc (below_modes dual (k+1) hu)

end
end TernaryLWE
