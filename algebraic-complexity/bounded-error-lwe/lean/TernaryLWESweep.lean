import TernaryLWESupport

/-! Sweeping one edge preserves the other internal cubic ideals and
fixes functions missing an incident block. -/
namespace TernaryLWE
noncomputable section

variable {F σ ι β : Type} [Field F] {w : Fin 3 → σ → F}
  {p : Fn σ F} {N k : ℕ}

theorem diff_comm (u v : σ → F) (p : Fn σ F) : diff u (diff v p) = diff v (diff u p) := by
  ext x
  simp only [diff_at, add_assoc x, add_comm u v]
  abel

theorem mixed_zero (i : Fin 3) (z : diff (w i) p = 0) : mixed w p = 0 := by
  change diff (w 2) (diff (w 1) (diff (w 0) p)) = 0
  fin_cases i
  · change diff (w 0) p = 0 at z
    rw [z,map_zero,map_zero]
  · change diff (w 1) p = 0 at z
    rw [diff_comm (w 1),z,map_zero,map_zero]
  · change diff (w 2) p = 0 at z
    rw [diff_comm (w 2),diff_comm (w 2),z,map_zero,map_zero]

variable [Fintype σ] {a b : σ → F}

theorem mixed_mul (hw : ∀ i, axis b (w i) = 0) (p : Fn σ F) :
    mixed w (p * lead b) = mixed w p * lead b := by
  have fixed (i) : diff (w i) (lead b) = 0 := by
    ext x; simp [diff_at,lead_eq,axis_add,hw i]
  simp only [mixed,LinearMap.comp_apply,diff_mul_fixed _ _ _ (fixed _)]

theorem sweep_mul (hw : ∀ i, axis b (w i) = 0) (a : σ → F) (d : ℕ) (p : Fn σ F) :
    sweep a w d (p * lead b) = sweep a w d p * lead b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sweep,LinearMap.comp_apply,remove_apply,ih,mixed_mul hw,sub_mul,smul_mul_assoc]
    rw [mul_right_comm _ (lead b)]

theorem sweep_low (hp : p ∈ below (N+1)) (a : σ → F) (w : Fin 3 → σ → F) (d : ℕ) :
    sweep a w d p ∈ below (N+1) := by
  induction d with
  | zero => exact hp
  | succ d ih =>
    rw [sweep,LinearMap.comp_apply,remove_apply]
    exact Submodule.sub_mem _ ih (Submodule.smul_mem _ _ (cube_product a (mixed_low ih w)))

variable [DecidableEq β] [DecidableEq ι] [Fintype ι]
  {block : σ → β} {edge : ι → Finset β} {S : Finset β} {A : ι → σ → F}

/-- Each omitted block kills one of the three differences. Directions
may be repeated for edges of arity below three. -/
def Covers (block : σ → β) (E : Finset β) (w : Fin 3 → σ → F) : Prop :=
  ∀ c ∈ E, ∃ i, Based block {c} (w i)

omit [Fintype σ] [DecidableEq β] in
theorem mixed_miss {E : Finset β} (cover : Covers block E w) (ns : ¬ E ⊆ S)
    (hp : p ∈ localFns F block S) : mixed w p = 0 := by
  obtain ⟨c,hc,out⟩ := Finset.not_subset.mp ns
  obtain ⟨i,hi⟩ := cover c hc
  apply mixed_zero i (local_vanish hp _)
  intro j hj
  apply hi
  rw [Finset.mem_singleton]
  exact fun eq => out (eq ▸ hj)

theorem one_remove (i : ι) (cover : Covers block (edge i) w) (d : ℕ)
    (hp : p ∈ localFns F block S ⊓ below (k+4)) :
    p - remove (A i) w d p ∈ (blockSpace F block edge k S).map (act (lead ∘ A)) := by
  rw [remove_apply,sub_sub_cancel]
  by_cases sub : edge i ⊆ S
  · have loc : mixed w p ∈ localFns F block S :=
      local_diff (local_diff (local_diff hp.1 _) _) _
    have deg : mixed w p ∈ below (k+1) := by simpa using mixed_low hp.2 w
    apply Submodule.smul_mem
    exact ⟨_, insert_local i sub loc deg, act_single ..⟩
  · rw [mixed_miss cover sub hp.1]
    simp

theorem sweep_change (based : ∀ i, Based block (edge i) (A i))
    (i : ι) (cover : Covers block (edge i) w) (d : ℕ)
    (hp : p ∈ localFns F block S ⊓ below (k+4)) :
    p - sweep (A i) w d p ∈ (blockSpace F block edge k S).map (act (lead ∘ A)) ∧
    sweep (A i) w d p ∈ localFns F block S ⊓ below (k+4) := by
  induction d with
  | zero =>
    change p-p ∈ _ ∧ p ∈ localFns F block S ⊓ below (k+4)
    exact ⟨by simp,hp⟩
  | succ d ih =>
    have step := one_remove (A := A) i cover d ih.2
    have H := Submodule.add_mem _ ih.1 step
    rw [sub_add_sub_cancel] at H
    rw [sweep,LinearMap.comp_apply]
    refine ⟨H,?_⟩
    obtain ⟨x,hx,eq⟩ := H
    have hh := local_image based hx
    rw [eq] at hh
    simpa only [sub_sub_cancel] using Submodule.sub_mem _ hp hh

end
end TernaryLWE
