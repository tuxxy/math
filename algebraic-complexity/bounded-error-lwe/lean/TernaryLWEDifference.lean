import TernaryLWEInternal

/-! A mixed finite difference can replace the mixed partial derivative
on the base grid. This module tracks the leading power in a given axis
while discarding lower total degree. -/
namespace TernaryLWE
open MvPolynomial
noncomputable section

variable {F σ : Type} [Field F]

def diff (w : σ → F) : Fn σ F →ₗ[F] Fn σ F where
  toFun p x := p (x+w) - p x
  map_add' := by intros; ext; simp; abel
  map_smul' := by intros; ext; simp [mul_sub]

theorem diff_at (w : σ → F) (p : Fn σ F) (x : σ → F) :
    diff w p x = p (x+w) - p x := rfl

theorem diff_mul (w : σ → F) (p g : Fn σ F) :
    diff w (p*g) = diff w p * g + p * diff w g + diff w p * diff w g := by
  ext x
  simp only [diff_at,Pi.mul_apply,Pi.add_apply]
  ring

theorem diff_mul_fixed (w : σ → F) (p g : Fn σ F) (hg : diff w g = 0) :
    diff w (p*g) = diff w p * g := by simp [diff_mul,hg]

theorem diff_below (w : σ → F) {k : ℕ} {u : Fn σ F} (hu : u ∈ below k) :
    diff w u ∈ below (k-1) := by
  rcases mem_below.mp hu with rfl | ⟨p,hp,rfl⟩
  · simp
  rw [← support_sum_monomial_coeff p,map_sum,map_sum]
  apply Submodule.sum_mem
  intro m hm
  have ind : ∀ l, (monomial m (p.coeff m)).totalDegree < l →
      diff w (values (monomial m (p.coeff m))) ∈ below (l-1) := by
    refine MvPolynomial.induction_on_monomial (motive := fun q : MvPolynomial σ F =>
      ∀ l, q.totalDegree < l → diff w (values q) ∈ below (l-1)) ?_ ?_ _ _
    · intro c l _
      have h : diff w (values (C c)) = 0 := by ext x; simp [diff_at]
      rw [h]; exact Submodule.zero_mem _
    · intro q j ih l hl
      by_cases z : q = 0
      · simp [z]
      rw [totalDegree_mul_of_isDomain z (X_ne_zero _), totalDegree_X] at hl
      rw [map_mul, diff_mul]
      have dx : diff w (values (X j)) = values (C (w j)) := by ext x; simp [diff_at]
      rw [dx]
      have dh := ih (l-1) (by omega)
      have dc : values (C (w j) : MvPolynomial σ F) ∈ below 1 := below_values (by simp)
      have xd : values (X j : MvPolynomial σ F) ∈ below 2 := below_values (by simp)
      exact Submodule.add_mem _ (Submodule.add_mem _ (below_mul dh xd (by omega))
        (below_mul (below_values (k := l-1) (by omega)) dc (by omega))) (below_mul dh dc (by omega))
  exact ind k ((totalDegree_monomial_le _ _).trans_lt ((le_totalDegree hm).trans_lt hp))

variable [Fintype σ]

theorem axis_add (a x y : σ → F) : axis a (x+y) = axis a x + axis a y := by
  simp [axis,form,mul_add,Finset.sum_add_distrib]

theorem diff_axis {a w : σ → F} (hw : axis a w = 1) : diff w (axis a) = 1 := by
  ext x
  simp [diff_at,axis_add,hw]

theorem diff_fixed {a v : σ → F} {h : Fn σ F} (fix : FixedOn a v h) (w : σ → F) :
    FixedOn a v (diff w h) := by
  intro x t
  have he : line a v x t + w = line a v (x+w) (t+axis a w) := by
    simp only [line,axis_add,add_sub_add_right_eq_sub]
    abel
  rw [diff_at,diff_at,he,fix,fix]

/-- At total degree N, keep terms of axis order at least d.
No truncation in the generating set is needed because an axis power
at least q contributes only to lower total degree. -/
def band (a v : σ → F) (N d : ℕ) : Submodule F (Fn σ F) :=
  below N ⊔ Submodule.span F {u | ∃ (h : Fn σ F) (r : ℕ), FixedOn a v h ∧ d ≤ r ∧
    h ∈ below (N+1-r) ∧ u = h * axis a ^ r}

variable {a v w : σ → F} {N d r : ℕ} {h : Fn σ F}

theorem band_term (fix : FixedOn a v h) (dr : d ≤ r) (hd : h ∈ below (N+1-r)) :
    h * axis a ^ r ∈ band a v N d :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨h,r,fix,dr,hd,rfl⟩)

theorem band_low : (below N : Submodule F (Fn σ F)) ≤ band a v N d := le_sup_left

theorem band_mono (dr : d ≤ r) : band a v N r ≤ band a v N d := by
  apply sup_le_sup le_rfl
  apply Submodule.span_mono
  rintro _ ⟨h,l,f,hl,g,rfl⟩
  exact ⟨h,l,f,dr.trans hl,g,rfl⟩

theorem band_mul {p : Fn σ F} (hp : p ∈ band a v N d) :
    p * axis a ∈ band a v (N+1) (d+1) := by
  have inc : band a v N d ≤ (band a v (N+1) (d+1)).comap (LinearMap.mulRight F (axis a)) := by
    apply sup_le
    · intro x hx
      have ha : axis a ∈ below 2 := by simpa using axis_pow a 1
      exact band_low (below_mul hx ha (by omega))
    · apply Submodule.span_le.mpr
      rintro _ ⟨h,r,f,hr,g,rfl⟩
      change h * axis a ^ r * axis a ∈ band a v (N+1) (d+1)
      rw [mul_assoc, ← pow_succ]
      exact band_term f (by omega) (by rwa [Nat.add_sub_add_right])
  exact inc hp

theorem diff_term (hw : axis a w = 1) (fix : FixedOn a v h)
    (hd : h ∈ below (N+1-d)) :
    diff w (h * axis a ^ (d+1)) - (↑(d+1) : F) • (h * axis a ^ d) ∈
      band a v N (d+1) := by
  induction d generalizing N with
  | zero =>
    simp only [Nat.sub_zero] at hd
    have dh := diff_below w hd
    rw [Nat.add_sub_cancel] at dh
    change diff w (h * axis a ^ 1) - (↑(1 : ℕ) : F) • (h * axis a ^ 0) ∈ band a v N 1
    simp only [pow_one, pow_zero, diff_mul, diff_axis hw, mul_one, Nat.cast_one,one_smul,
      show ∀ x y z : Fn σ F, x+y+z-y=x+z by intros; abel]
    have ht := band_term (N := N) (d := 1) (diff_fixed fix w) le_rfl (by simpa using dh)
    rw [pow_one] at ht
    exact Submodule.add_mem _ ht (band_low dh)
  | succ d ih =>
    cases N with
    | zero =>
      have : h = 0 := by simpa [below] using hd
      simp [this]
    | succ N =>
      rw [Nat.add_sub_add_right] at hd
      by_cases sm : N < d
      · have : h = 0 := by simpa [below,show N+1-d=0 by omega] using hd
        simp [this]
      have err := band_mul (ih hd)
      have dz := diff_below w (below_mul (n := N+2) hd (axis_pow a (d+1)) (by omega))
      have low : diff w (h * axis a ^ (d+1)) ∈ band a v (N+1) (d+1+1) :=
        band_low (by simpa using dz)
      rw [pow_succ _ (d+1), ← mul_assoc, diff_mul, diff_axis hw,mul_one,mul_one]
      have hh := Submodule.add_mem _ err low
      rw [sub_mul,smul_mul_assoc,mul_assoc h, ← pow_succ] at hh
      rw [Nat.cast_add, Nat.cast_one,add_smul,one_smul]
      convert hh using 1
      abel


theorem diff_band (hw : axis a w = 1) {p : Fn σ F} (hp : p ∈ band a v (N+1) (d+1)) :
    diff w p ∈ band a v N d := by
  have inc : band a v (N+1) (d+1) ≤ (band a v N d).comap (diff w) := by
    apply sup_le
    · intro x hx
      exact band_low (by simpa using diff_below w hx)
    apply Submodule.span_le.mpr
    rintro _ ⟨h,r,f,hr,g,rfl⟩
    cases r with
    | zero => omega
    | succ r =>
      rw [Nat.add_sub_add_right] at g
      have hh := band_mono (d := d) (by omega : d ≤ r+1) (diff_term hw f g)
      have dd := band_term f (by omega : d ≤ r) g
      change diff w (h * axis a ^ (r+1)) ∈ band a v N d
      simpa only [sub_add_cancel] using Submodule.add_mem _ hh
        ((band a v N d).smul_mem (↑(r+1) : F) dd)
  exact inc hp

theorem band_top [Fintype F] : band a v N (Fintype.card F) ≤ below N := by
  apply sup_le le_rfl
  apply Submodule.span_le.mpr
  rintro _ ⟨h,r,_,hr,g,rfl⟩
  by_cases sm : N < r
  · have : h = 0 := by simpa [below,show N+1-r=0 by omega] using g
    simp [this]
  have drop : axis a ^ r = axis a ^ (r - Fintype.card F + 1) := by
    calc
      _ = axis a ^ (r - Fintype.card F) * axis a ^ Fintype.card F := by
        rw [← pow_add,Nat.sub_add_cancel hr]
      _ = _ := by ext x; simp [pow_succ,FiniteField.pow_card]
  rw [drop]
  have : 1 < Fintype.card F := Fintype.one_lt_card
  exact below_mul g (axis_pow _ _) (by omega)

theorem lead_band [Fintype F] (dual : axis a v = 1) (hd : h ∈ below (N+1)) :
    h * lead a ∈ band a v (N+3) 3 := by
  have inc : modes a v (N+1) ≤ (band a v (N+3) 3).comap (LinearMap.mulRight F (lead a)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,r,f,_,hg,rfl⟩
    change g * axis a ^ r * lead a ∈ band a v (N+3) 3
    rw [lead_eq, mul_assoc, ← pow_add]
    exact band_term f (by omega) (by rwa [show N+3+1-(r+3) = N+1-r by omega])
  exact inc (below_modes dual (N+1) hd)

end
end TernaryLWE
