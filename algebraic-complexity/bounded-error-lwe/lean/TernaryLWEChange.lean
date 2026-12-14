import TernaryLWEPull

/-! Equivariance of the truncated leading complex under an invertible
change of row coordinates over the extension field. -/
namespace TernaryLWE.Ext
open MvPolynomial
noncomputable section

variable (F : Type) {σ ι K : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [DecidableEq K] [Fintype σ] [DecidableEq σ]
  [ExpChar K (Fintype.card F)] {k t : ℕ}

theorem pull_power (E : (σ → K) ≃ₗ[K] (σ → K)) (a : σ → K)
    (r : ℕ) {u : Grid F σ K} (hu : u ∈ level F (k+1-r)) :
    pull F E (u * ax F a ^ r) - pull F E u * ax F (E a) ^ r ∈ level F k := by
  by_cases sm : k < r
  · have : u = 0 := by simpa [level,show k+1-r=0 by omega] using hu
    simp [this]
  rw [show k+1-r=k-r+1 by omega] at hu
  have du := repr_degree F hu
  have dp : (interpolate F u * form a ^ r).totalDegree ≤ k := by
    have d := (totalDegree_pow (form a) r).trans (Nat.mul_le_mul_left _ (form_degree _))
    exact (totalDegree_mul _ _).trans (by omega)
  have H := pull_vals F E dp
  rw [map_mul,vals_interpolate,map_pow,map_mul (changeVars E),map_pow (changeVars E),change_form,map_mul (vals F),map_pow (vals F)] at H
  exact H

theorem pull_inverse (E : (σ → K) ≃ₗ[K] (σ → K)) {u : Grid F σ K}
    (hu : u ∈ level F (k+1)) :
    pull F E.symm (pull F E u) - u ∈ level F k := by
  have eq : (changeVars E.symm).comp (changeVars E) = AlgHom.id K _ := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply, show changeVars E (X i) = form (E (unitRow i)) from aeval_X _ _,
      change_form,LinearEquiv.symm_apply_apply,form_unit]
    rfl
  have H := pull_vals F E.symm ((change_le E _).trans (repr_degree F hu))
  rw [← AlgHom.comp_apply (changeVars E.symm) (changeVars E),eq,AlgHom.id_apply,vals_interpolate] at H
  exact H

variable [DecidableEq ι]

omit [Fintype F] [DecidableEq K] [DecidableEq σ] [ExpChar K (Fintype.card F)] in
theorem single_low (A : ι → σ → K) (i : ι) {x : Grid F σ K} (hx : x ∈ level F k) :
    Pi.single i x ∈ cols F A t k := by
  apply Submodule.subset_span
  apply Col.lower
  intro j
  by_cases h : j = i
  · simpa [h]
  simp [h]

theorem pull_cols (E : (σ → K) ≃ₗ[K] (σ → K)) (A : ι → σ → K)
    {a : ι → Grid F σ K} (h : a ∈ cols F A t k) :
    (fun i => pull F E (a i)) ∈ cols F (E ∘ A) t k := by
  let V := cols F (E ∘ A) t k
  have sing (i : ι) (x : Grid F σ K) : (fun j => pull F E ((Pi.single i x : ι → Grid F σ K) j)) =
      (Pi.single i (pull F E x) : ι → Grid F σ K) := by
    funext j
    by_cases h : j = i <;> simp [h]
  have err (i j : ι) (r : ℕ) (u : Grid F σ K) (du : u ∈ level F (k+1-r)) :
      Pi.single i (pull F E (u * ax F (A j) ^ r)) -
        Pi.single i (pull F E u * ax F (E (A j)) ^ r) ∈ V := by
    rw [← Pi.single_sub]
    exact single_low F _ _ (pull_power F E (A j) r du)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h
  · intro x hx
    change Col F _ _ _ _ at hx
    cases hx with
    | lower u hu => exact Submodule.subset_span (Col.lower _ (fun i => pull_level F E (hu i)))
    | pair i j u du =>
      have pair : Pi.single i (pull F E u * ax F (E (A j)) ^ 3) -
          Pi.single j (pull F E u * ax F (E (A i)) ^ 3) ∈ V :=
        Submodule.subset_span (Col.pair i j _ (pull_level F E du))
      have H := V.sub_mem (V.add_mem (err i j 3 u du) pair) (err j i 3 u du)
      rw [sub_add_sub_cancel,sub_sub_sub_cancel_right] at H
      simp only [Pi.sub_apply,map_sub]
      rw [← sing,← sing] at H
      exact H
    | field i u du =>
      have field : Pi.single i (pull F E u * ax F (E (A i)) ^ (2*t)) ∈ V :=
        Submodule.subset_span (Col.field i _ (pull_level F E du))
      rw [sing]
      exact (V.sub_mem_iff_left field).mp (err i i _ u du)
  · simp only [Pi.zero_apply,map_zero]
    exact V.zero_mem
  · intro x y _ _ hx hy
    simp only [Pi.add_apply,map_add]
    exact V.add_mem hx hy
  · intro c x _ hx
    simp only [Pi.smul_apply,map_smul]
    exact V.smul_mem c hx

variable [Fintype ι]

theorem exact_of_change (E : (σ → K) ≃ₗ[K] (σ → K)) (A : ι → σ → K)
    (good : Exact F (E ∘ A) t k) : Exact F A t k := by
  intro a deg cycle
  let b := fun i => pull F E (a i)
  have transferred : action F (E ∘ A) b ∈ level F (k+3) := by
    have diff : pull F E (action F A a) - action F (E ∘ A) b ∈ level F (k+3) := by
      rw [action_apply,action_apply,map_sum,← Finset.sum_sub_distrib]
      apply Submodule.sum_mem
      intro i _
      exact pull_power F E (A i) 3 (by simpa using deg i)
    exact (Submodule.sub_mem_iff_right _ (pull_level F E cycle)).mp diff
  have hb := good b (fun i => pull_level F E (deg i)) transferred
  have back := pull_cols F E.symm _ hb
  rw [show E.symm ∘ (E ∘ A) = A by ext i; simp] at back
  have h : (fun i => pull F E.symm (b i)) - a ∈ cols F A t k :=
    Submodule.subset_span (Col.lower _ (fun i => pull_inverse F E (deg i)))
  exact (Submodule.sub_mem_iff_right _ back).mp h

end
end TernaryLWE.Ext
