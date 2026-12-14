import Products

/-!
A short proof supplies a small family of forbidden sets. Saturation
keeps all pairs while bounding the number of forbidden one-coordinate
extensions of every surviving small set. No independent vertex set of
linear size is required.
-/
namespace TernaryLWE.Extension
open scoped Classical
noncomputable section

variable {σ : Type} [DecidableEq σ] [Fintype σ] {s R : ℕ}

abbrev Family (σ : Type) := Finset (Finset σ)

def loads (H : Family σ) (U : Finset σ) := (H.filter (U ⊆ ·)).card

def survives (H : Family σ) (s R : ℕ) (T : Finset σ) : Prop :=
  ∀ U ⊆ T, loads H U < R^(s-U.card)

def blocked (L : Finset σ → Prop) (T : Finset σ) :=
  Finset.univ.filter (fun i => ¬L (insert i T))

structure Thick (L : Finset σ → Prop) (s B : ℕ) : Prop where
  down : ∀ {U T}, U ⊆ T → L T → L U
  pairs : ∀ T, T.card ≤ 2 → L T
  few : ∀ T, L T → T.card < s → (blocked L T).card ≤ B

variable {H : Family σ}

omit [Fintype σ] in
lemma forbidden (R s : ℕ) {U T : Finset σ} (hu : U ∈ H) (h : U.card = s)
    (sub : U ⊆ T) : ¬survives H s R T := by
  intro live
  have sm := live U sub
  rw [h,Nat.sub_self,pow_zero] at sm
  have pos : 0 < loads H U := Finset.card_pos.mpr
    ⟨U,Finset.mem_filter.mpr ⟨hu,Finset.Subset.refl _⟩⟩
  omega

lemma sum_loads (all : ∀ U ∈ H, U.card = s) (U : Finset σ) :
    ∑ i, loads H (insert i U) = loads H U * s := by
  unfold loads
  simp only [Finset.card_filter,Finset.insert_subset_iff]
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro W hw
  by_cases sub : U ⊆ W
  · simp [sub,all W hw]
  · simp [sub]

def crowd (H : Family σ) (s R : ℕ) (U : Finset σ) :=
  Finset.univ.filter (fun i => R^(s-U.card-1) ≤ loads H (insert i U))

lemma crowd_bound (all : ∀ U ∈ H, U.card = s) (pos : 0 < R)
    {U : Finset σ} (small : U.card < s) (le : loads H U < R^(s-U.card)) :
    (crowd H s R U).card ≤ s*R := by
  let v := R^(s-U.card-1)
  have bd : (crowd H s R U).card * v ≤ ∑ i, loads H (insert i U) := by
    calc
      _ = ∑ _i ∈ crowd H s R U, v := by simp
      _ ≤ ∑ i ∈ crowd H s R U, loads H (insert i U) :=
        Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp hi).2)
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [sum_loads all] at bd
  have eq : R^(s-U.card) = v*R := by
    unfold v
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < v by unfold v; positivity)
  exact bd.trans ((Nat.mul_le_mul_right s le.le).trans (by rw [eq]; exact le_of_eq (by ring)))

theorem thick_survives (all : ∀ U ∈ H, U.card = s) (pos : 0 < R)
    (few : H.card < R^(s-2)) :
    Thick (survives H s R) s (2^s*(s*R)) := by
  refine ⟨fun inc live U sub => live U (sub.trans inc),?_,?_⟩
  · intro T ht U sub
    apply lt_of_le_of_lt (Finset.card_filter_le _ _)
    exact few.trans_le (Nat.pow_le_pow_right pos
      (Nat.sub_le_sub_left ((Finset.card_le_card sub).trans ht) _))
  intro T ok ht
  have inc : blocked (survives H s R) T ⊆ T.powerset.biUnion (crowd H s R) := by
    intro i hi
    have fail := (Finset.mem_filter.mp hi).2
    unfold survives at fail
    push Not at fail
    obtain ⟨W,hw,large⟩ := fail
    have inside : i ∈ W := by
      by_contra miss
      exact large.not_gt (ok W (fun l hl => (Finset.mem_insert.mp (hw hl)).resolve_left
        (fun eq => miss (eq ▸ hl))))
    have sub : W.erase i ⊆ T := by
      intro j hj
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
      exact (Finset.mem_insert.mp (hw mem)).resolve_left ne
    refine Finset.mem_biUnion.mpr ⟨W.erase i,Finset.mem_powerset.mpr sub,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    have size := Finset.card_pos.mpr ⟨i,inside⟩
    rw [Finset.insert_erase inside,Finset.card_erase_of_mem inside,
      show s-(W.card-1)-1 = s-W.card by omega]
    exact large
  apply (Finset.card_le_card inc).trans
  apply le_trans (b:=T.powerset.card*(s*R))
  · apply Finset.card_biUnion_le_card_mul
    intro U hu
    have sub := Finset.mem_powerset.mp hu
    exact crowd_bound all pos ((Finset.card_le_card sub).trans_lt ht) (ok U sub)
  rw [Finset.card_powerset]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht.le)

omit [Fintype σ] in
theorem marks (M : Family σ) (s : ℕ) :
    ∃ H : Family σ, H.card ≤ M.card ∧ (∀ U ∈ H, U.card = s) ∧
      ∀ T ∈ M, s ≤ T.card → ∃ U ∈ H, U ⊆ T := by
  let L := M.filter (fun T => s ≤ T.card)
  choose f hf size using fun T : L =>
    Finset.exists_subset_card_eq ((Finset.mem_filter.mp T.property).2)
  refine ⟨L.attach.image f,Finset.card_image_le.trans (by
    rw [Finset.card_attach]; exact Finset.card_filter_le _ _),?_,?_⟩
  · intro U hU
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hU
    exact size T
  intro T ht big
  let t : L := ⟨T,Finset.mem_filter.mpr ⟨ht,big⟩⟩
  exact ⟨f t,Finset.mem_image_of_mem f (Finset.mem_attach _ _),hf t⟩

end
end TernaryLWE.Extension
