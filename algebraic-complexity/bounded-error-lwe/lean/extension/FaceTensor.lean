import ShortProof

/-! On a support larger by three, one shift contributes exactly one
entry of the original cubic tensor, times a nonzero scale. -/
namespace TernaryLWE.Extension
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {f g : FaceFn σ F} {p : MvPolynomial σ F}

variable {T U : Finset σ} {i j k : σ}

omit [Fintype σ] in
lemma alt_gate_insert (hi : i ∉ U) (miss : i ∉ T) (f : FaceFn σ F) :
    alt (insert i U) (gate T f) =
      alt U (gate T (fun V => f V - f (insert i V))) := by
  rw [alt_insert hi]
  congr 1
  ext V
  have eq : T ⊆ insert i V ↔ T ⊆ V := by
    exact ⟨fun h j hj => (Finset.mem_insert.mp (h hj)).resolve_left
      (fun e => miss (e ▸ hj)), fun h => h.trans (Finset.subset_insert _ _)⟩
  simp [gate,eq]
  split <;> simp

omit [Fintype σ] in
lemma alt_gate_self (T : Finset σ) (f : FaceFn σ F) :
    alt T (gate T f) = (-1:F)^T.card * f T := by
  change (∑ V ∈ T.powerset, (-1:F)^V.card * gate T f V) = _
  rw [Finset.sum_eq_single_of_mem T (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
  · simp [gate]
  intro V hv ne
  have miss : ¬T ⊆ V := fun h => ne (Finset.Subset.antisymm (Finset.mem_powerset.mp hv) h)
  simp [gate,miss]

omit [Fintype σ] in
lemma alt_gate_miss (no : ¬T ⊆ U) (f : FaceFn σ F) : alt U (gate T f) = 0 := by
  apply Finset.sum_eq_zero
  intro V hv
  have miss : ¬T ⊆ V := fun h => no (h.trans (Finset.mem_powerset.mp hv))
  simp [gate,miss]

lemma face_form (a x : σ → F) (hi : i ∉ T) :
    eval (base (insert i T) x) (form a) = eval (base T x) (form a) + x i * a i := by
  have re (V : Finset σ) : eval (base V x) (form a) = ∑ j ∈ V, a j * x j := by
    simp [form,base,mul_ite]
  rw [re,re,Finset.sum_insert hi,mul_comm (x i),add_comm]

lemma alt_shift (a x : σ → F) (b : F) (hi : i ∉ T) (hj : j ∉ T) (hk : k ∉ T)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    alt (insert i (insert j (insert k T))) (gate T (onFaces x (sample a b))) =
      -((-1:F)^T.card) * 6 * (x i * x j * x k) * (a i * a j * a k) := by
  have h₁ : i ∉ insert j (insert k T) := by simp [ij,ik,hi]
  have h₂ : j ∉ insert k T := by simp [jk,hj]
  have h₃ : i ∉ insert j T := by simp [ij,hi]
  have h₄ : i ∉ insert k T := by simp [ik,hi]
  rw [alt_gate_insert h₁ hi,alt_gate_insert h₂ hj,alt_gate_insert hk hk,alt_gate_self]
  have view (V : Finset σ) : onFaces x (sample a b) V = eval (base V x) (sample a b) := rfl
  simp only [view]
  simp only [sample,cube,map_sub,map_pow,eval_C,
    face_form a x h₁,face_form a x h₂,face_form a x h₃,face_form a x h₄,
    face_form a x hi,face_form a x hj,face_form a x hk]
  ring

lemma alt_col (c : ι → F) (hi : i ∉ T) (hj : j ∉ T) (hk : k ∉ T)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    alt (insert i (insert j (insert k T))) (col A b x T c) =
      -((-1:F)^T.card) * 6 * (x i * x j * x k) * entry A c i j k := by
  change alt _ (∑ h, c h • gate T (onFaces x (sample (A h) (b h)))) = _
  rw [map_sum,entry,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [map_smul,alt_shift _ _ _ hi hj hk ij ik jk,smul_eq_mul]
  ring

lemma alt_col_miss (c : ι → F) (no : ¬T ⊆ U) : alt U (col A b x T c) = 0 := by
  change alt _ (∑ h, c h • gate T (onFaces x (sample (A h) (b h)))) = _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro h _
  rw [map_smul,alt_gate_miss no,smul_zero]

lemma Fall.coupled {c : Table σ ι F} (fall : Fall L A b x d c) (six : (6:F) ≠ 0)
    (hx : ∀ i, x i ≠ 0) (nt : c T ≠ 0)
    (hi : i ∉ T) (hj : j ∉ T) (hk : k ∉ T) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (val : entry A (c T) i j k ≠ 0) (ok : L (insert i (insert j (insert k T)))) :
    ∃ V, V ≠ T ∧ V ⊆ insert i (insert j (insert k T)) ∧ c V ≠ 0 := by
  let W := insert i (insert j (insert k T))
  have card : W.card = d+3 := by
    simp [W,Finset.card_insert_of_notMem,ij,ik,jk,hi,hj,hk,(fall.layer T nt).2]
  have z := fall.cancel W ok card
  change alt W (∑ V, col A b x V (c V)) = 0 at z
  by_contra! h
  rw [map_sum,Finset.sum_eq_single_of_mem T (Finset.mem_univ _)] at z
  · unfold W at z
    rw [alt_col _ hi hj hk ij ik jk] at z
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by simp))) six)
      (mul_ne_zero (mul_ne_zero (hx _) (hx _)) (hx _))) val) z
  intro V _ ne
  by_cases inc : V ⊆ W
  · rw [h V ne inc,map_zero,map_zero]
  exact alt_col_miss _ inc

end
end TernaryLWE.Extension
