import TernaryLWEDifference

/-! A concrete mixed operator for the section on each edge. At axis
power d+3 its diagonal coefficient is (d+3)(d+2)(d+1). Each pass
removes one possible leading power. -/
namespace TernaryLWE
noncomputable section

variable {F σ : Type} [Field F] [Fintype σ]
  {a v : σ → F} {w : Fin 3 → σ → F} {N d : ℕ}

def mixed (w : Fin 3 → σ → F) : Fn σ F →ₗ[F] Fn σ F :=
  (diff (w 2)).comp ((diff (w 1)).comp (diff (w 0)))

def diag (F : Type) [Field F] (d : ℕ) : F :=
  (↑(d+3) : F) * ((↑(d+2) : F) * (↑(d+1) : F))

def remove (a : σ → F) (w : Fin 3 → σ → F) (d : ℕ) : Fn σ F →ₗ[F] Fn σ F :=
  LinearMap.id - (diag F d)⁻¹ • (LinearMap.mulRight F (lead a)).comp (mixed w)

theorem remove_apply (a : σ → F) (w : Fin 3 → σ → F) (d : ℕ) (p : Fn σ F) :
    remove a w d p = p - (diag F d)⁻¹ • (mixed w p * lead a) := rfl

omit [Fintype σ] in
theorem mixed_low {p : Fn σ F} (hp : p ∈ below N) (w : Fin 3 → σ → F) :
    mixed w p ∈ below (N-3) :=
  diff_below _ (diff_below _ (diff_below _ hp))

theorem remove_low {p : Fn σ F} (hp : p ∈ below (N+3))
    (a : σ → F) (w : Fin 3 → σ → F) (d : ℕ) : remove a w d p ∈ below (N+3) := by
  have hh := mixed_low hp w
  rw [Nat.add_sub_cancel] at hh
  rw [remove_apply,lead_eq]
  exact Submodule.sub_mem _ hp (Submodule.smul_mem _ _ (below_mul hh (axis_pow _ _) (by omega)))

theorem diff_next {u : σ → F} (hu : axis a u = 1) {h : Fn σ F} (fix : FixedOn a v h)
    (hd : h ∈ below (N+1-d)) {p : Fn σ F} {c : F}
    (hp : p - c • (h * axis a ^ (d+1)) ∈ band a v (N+1) (d+2)) :
    diff u p - (c * (↑(d+1) : F)) • (h * axis a ^ d) ∈ band a v N (d+1) := by
  have H := Submodule.add_mem _ (diff_band hu hp)
    ((band a v N (d+1)).smul_mem c (diff_term hu fix hd))
  rwa [map_sub,map_smul,smul_sub,← mul_smul,sub_add_sub_cancel] at H

theorem mixed_diag (hw : ∀ i, axis a (w i) = 1) {h : Fn σ F}
    (fix : FixedOn a v h) (hd : h ∈ below (N+1-d)) :
    mixed w (h * axis a ^ (d+3)) - diag F d • (h * axis a ^ d) ∈ band a v N (d+1) := by
  have f := diff_term (N := N+2) (d := d+2) (hw 0) fix
    (by rwa [show N+2+1-(d+2)=N+1-d by omega])
  have g := diff_next (N := N+1) (d := d+1) (hw 1) fix
    (by rwa [show N+1+1-(d+1)=N+1-d by omega]) f
  rw [diag, ← mul_assoc]
  exact diff_next (hw 2) fix hd g

theorem remove_band (hw : ∀ i, axis a (w i) = 1) (hc : diag F d ≠ 0)
    {p : Fn σ F} (hp : p ∈ band a v (N+3) (d+3)) :
    remove a w d p ∈ band a v (N+3) (d+4) := by
  have inc : band a v (N+3) (d+3) ≤ (band a v (N+3) (d+4)).comap (remove a w d) := by
    apply sup_le
    · intro x hx
      exact band_low (remove_low hx a w d)
    apply Submodule.span_le.mpr
    rintro _ ⟨h,r,f,hr,g,rfl⟩
    change remove a w d (h * axis a ^ r) ∈ band a v (N+3) (d+4)
    by_cases large : d+4 ≤ r
    · have h0 := band_term f large g
      have h1 := diff_band (hw 0) h0
      have h2 := diff_band (hw 1) h1
      have h3 := diff_band (hw 2) h2
      have H := band_mul (band_mul (band_mul h3))
      rw [mul_assoc, mul_assoc, show axis a * (axis a * axis a) = lead a by rw [lead_eq]; ring] at H
      rw [remove_apply]
      exact Submodule.sub_mem _ h0 (Submodule.smul_mem _ _ H)
    obtain rfl : r = d+3 := by omega
    rw [show N+3+1-(d+3)=N+1-d by omega] at g
    have H := band_mul (band_mul (band_mul (mixed_diag hw f g)))
    rw [mul_assoc, mul_assoc, show axis a * (axis a * axis a) = lead a by rw [lead_eq]; ring,
      sub_mul,smul_mul_assoc,mul_assoc h,show axis a ^ d * lead a = axis a ^ (d+3) by
        rw [lead_eq,pow_add]] at H
    have H' := Submodule.neg_mem _ ((band a v (N+3) (d+4)).smul_mem (diag F d)⁻¹ H)
    rw [smul_sub,inv_smul_smul₀ hc,neg_sub] at H'
    exact H'
  exact inc hp

variable [Fintype F] [CharP F (Fintype.card F)]

theorem diag_ne (hd : d+3 < Fintype.card F) : diag F d ≠ 0 := by
  have cast (r : ℕ) (hr : 0 < r) (hs : r < Fintype.card F) : (r : F) ≠ 0 :=
    (CharP.cast_eq_zero_iff F (Fintype.card F) r).not.mpr (Nat.not_dvd_of_pos_of_lt hr hs)
  exact mul_ne_zero (cast _ (by omega) hd)
    (mul_ne_zero (cast _ (by omega) (by omega)) (cast _ (by omega) (by omega)))

def sweep (a : σ → F) (w : Fin 3 → σ → F) : ℕ → (Fn σ F →ₗ[F] Fn σ F)
  | 0 => LinearMap.id
  | d+1 => (remove a w d).comp (sweep a w d)

theorem sweep_lead (hw : ∀ i, axis a (w i) = 1) {p : Fn σ F} (hp : p ∈ below (N+1))
    (hq : 3 ≤ Fintype.card F) :
    sweep a w (Fintype.card F - 3) (p * lead a) ∈ below (N+3) := by
  have all (r : ℕ) (hr : r+3 ≤ Fintype.card F) :
      sweep a w r (p * lead a) ∈ band a (w 0) (N+3) (r+3) := by
    induction r with
    | zero => exact lead_band (hw 0) hp
    | succ r ih =>
      exact remove_band hw (diag_ne (by omega : r+3 < Fintype.card F)) (ih (by omega))
  have H := all (Fintype.card F - 3) (by omega)
  rw [Nat.sub_add_cancel hq] at H
  exact band_top H

end
end TernaryLWE
