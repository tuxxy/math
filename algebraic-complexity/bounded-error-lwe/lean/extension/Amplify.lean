import ColumnGuard

/-! A one-column zero bound amplified by maximal partial substitution.
The unused columns are exposed only after fixing the template. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable {X Y α β π : Type} [Fintype X] [Fintype Y]

lemma union_est (bad : X → Prop) (p : Y → X → Prop) (r u : ℕ)
    (sub : ∀ x, bad x → ∃ y, p y x) (bd : ∀ y, r * count (p y) ≤ u) :
    r * count bad ≤ Fintype.card Y * u := by
  have le : count bad ≤ ∑ y, count (p y) := by
    rw [count_swap p,count_sum]
    apply Finset.sum_le_sum
    intro x _
    split
    next h =>
      obtain ⟨y,hy⟩ := sub x h
      rw [count_eq,Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨y,hy⟩
    exact Nat.zero_le _
  apply (Nat.mul_le_mul_left _ le).trans
  rw [Finset.mul_sum]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun y _ => bd y)

lemma product_est (p : X → Y → Prop) (r : ℕ) (bd : ∀ x, r * count (p x) ≤ Fintype.card Y) :
    r * count (fun z : X × Y => p z.1 z.2) ≤ Fintype.card (X × Y) := by
  rw [count_sum,Fintype.sum_prod_type,Finset.mul_sum,Fintype.card_prod]
  simpa only [count_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun x _ => bd x)

lemma change_count (e : X ≃ Y) (p : Y → Prop) (r : ℕ)
    (h : r * count p ≤ Fintype.card Y) {bad : X → Prop}
    (sub : ∀ x, bad x → p (e x)) : r * count bad ≤ Fintype.card X := by
  have le : count bad ≤ count p := by
    rw [count_eq,count_eq]
    exact Nat.card_le_card_of_injective (fun z => ⟨e z.val,sub z.val z.property⟩)
      (fun _ _ h => Subtype.ext (e.injective (Subtype.mk.inj h)))
  rw [Fintype.card_congr e]
  exact (Nat.mul_le_mul_left _ le).trans h

variable [Fintype α] [Fintype β] [Fintype π]

lemma repeat_est [DecidableEq β] (p : α → Prop) (r : ℕ) (bd : r * count p ≤ Fintype.card α) :
    r ^ Fintype.card β * count (fun f : β → α => ∀ i, p (f i)) ≤
      Fintype.card (β → α) := by
  have le : count (fun f : β → α => ∀ i, p (f i)) ≤ count p ^ Fintype.card β := by
    rw [count_eq,count_eq,← Nat.card_eq_fintype_card,← Nat.card_fun]
    exact Nat.card_le_card_of_injective (fun z i => ⟨z.val i,z.property i⟩)
      (fun _ _ h => Subtype.ext (funext fun i => Subtype.mk.inj (congrFun h i)))
  rw [Fintype.card_fun]
  apply (Nat.mul_le_mul_left _ le).trans
  rw [← mul_pow]
  exact Nat.pow_le_pow_left bd _

variable [Fintype τ] [DecidableEq τ]

def patch (x y : τ → α) (T : Finset τ) : τ → α := fun i => if i ∈ T then y i else x i

def stalled (P : (τ → α) → Prop) (x : τ → α)
    (z : (τ ↪ π) × Finset τ × τ) (y : π → α) :=
  let v := patch x (y ∘ z.1) z.2.1
  P v ∧ ∀ l ∉ Set.range z.1, ¬P (Function.update v z.2.2 (y l))

omit [Fintype α] in
lemma stall_exists (P : (τ → α) → Prop) {x : τ → α} (good : P x)
    (room : Fintype.card τ ≤ Fintype.card π) (y : π → α)
    (bad : ¬∃ e : τ ↪ π, P (y ∘ e)) : ∃ z, stalled P x z y := by
  let S := (Finset.univ : Finset ((τ ↪ π) × Finset τ)).filter
    (fun z => P (patch x (y ∘ z.1) z.2))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
  have ne : S.Nonempty := ⟨(e,∅),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [patch]⟩⟩
  obtain ⟨⟨f,T⟩,mem,big⟩ := Finset.exists_max_image S (fun z => z.2.card) ne
  have ok : P (patch x (y ∘ f) T) := (Finset.mem_filter.mp mem).2
  obtain ⟨i,hi⟩ : ∃ i, i ∉ T := by
    by_contra! h
    have eq : patch x (y ∘ f) T = y ∘ f := funext (fun j => ite_eq_left (h j))
    exact bad ⟨f,eq ▸ ok⟩
  refine ⟨(f,T,i),ok,?_⟩
  intro l hl hy
  let g := f.trans (Equiv.swap (f i) l).toEmbedding
  have he : patch x (y ∘ g) (insert i T) =
      Function.update (patch x (y ∘ f) T) i (y l) := by
    funext j
    by_cases h : j = i
    · simp [patch,g,h]
    have miss : f j ≠ l := fun e => hl ⟨j,e⟩
    have eq : g j = f j := Equiv.swap_apply_of_ne_of_ne (f.injective.ne h) miss
    simp [patch,h,eq]
  have lt := Finset.card_lt_card (Finset.ssubset_insert hi)
  exact lt.not_ge (big (g,insert i T) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by change P (patch x (y ∘ g) (insert i T)); rwa [he]⟩))

abbrev rest (e : τ ↪ π) := {i : π // i ∉ Set.range e}

def splitOff (e : τ ↪ π) : (π → α) ≃ (τ → α) × (rest e → α) where
  toFun y := (y ∘ e,fun i => y i.val)
  invFun z i := if h : i ∈ Set.range e then z.1 h.choose else z.2 ⟨i,h⟩
  left_inv y := by
    funext i
    dsimp only
    split
    next h => exact congrArg y h.choose_spec
    rfl
  right_inv z := by
    apply Prod.ext
    · funext i
      have h : e i ∈ Set.range e := ⟨i,rfl⟩
      simp only [Function.comp_apply,dite_eq_left h,e.injective h.choose_spec]
    funext i
    simp [i.property]

variable [DecidableEq π]

lemma fresh_est (e : τ ↪ π) (r : ℕ) (fail : (τ → α) → α → Prop)
    (bd : ∀ u, r * count (fail u) ≤ Fintype.card α) (bad : (π → α) → Prop)
    (inc : ∀ y, bad y → ∀ i ∉ Set.range e, fail (y ∘ e) (y i)) :
    r^(Fintype.card π-Fintype.card τ) * count bad ≤ Fintype.card (π → α) := by
  have card : Fintype.card (rest e) = Fintype.card π - Fintype.card τ := by
    unfold rest
    rw [Fintype.card_subtype_compl]
    exact congrArg (Fintype.card π - ·) (Fintype.card_congr (Equiv.ofInjective e e.injective).symm)
  let p := fun u (g : rest e → α) => ∀ i : rest e, fail u (g i)
  have he (u) : r ^ Fintype.card (rest e) * count (p u) ≤ Fintype.card (rest e → α) :=
    repeat_est (β:=rest e) (fail u) r (bd u)
  have law := product_est p _ he
  rw [← card]
  exact change_count (splitOff (α:=α) e) (fun z => p z.1 z.2) _ law
    (fun y hy i => inc y hy i.val i.property)


lemma stalled_est (P : (τ → α) → Prop) (x : τ → α) (r : ℕ)
    (test : ∀ v, P v → ∀ i, r * count (fun a => ¬P (Function.update v i a)) ≤ Fintype.card α)
    (z : (τ ↪ π) × Finset τ × τ) :
    r^(Fintype.card π - Fintype.card τ) * count (stalled P x z) ≤ Fintype.card (π → α) := by
  let fail (u : τ → α) (a : α) := P (patch x u z.2.1) ∧
    ¬P (Function.update (patch x u z.2.1) z.2.2 a)
  have bd (u : τ → α) : r * count (fail u) ≤ Fintype.card α := by
    by_cases h : P (patch x u z.2.1)
    · exact (Nat.mul_le_mul_left _ (count_le (p:=fail u) (q:=fun a => ¬P (Function.update (patch x u z.2.1) z.2.2 a)) (fun _ hh => hh.2))).trans (test _ h z.2.2)
    simp [fail,h,count_sum]
  exact fresh_est z.1 r fail bd _ (fun y h i hi => ⟨h.1,h.2 i hi⟩)

theorem amplify (P : (τ → α) → Prop) {x : τ → α} (good : P x)
    (room : Fintype.card τ ≤ Fintype.card π) (r : ℕ)
    (test : ∀ v, P v → ∀ i, r * count (fun a => ¬P (Function.update v i a)) ≤ Fintype.card α) :
    r^(Fintype.card π - Fintype.card τ) *
      count (fun y : π → α => ¬∃ e : τ ↪ π, P (y ∘ e)) ≤
    (Fintype.card π ^ Fintype.card τ * (2^Fintype.card τ * Fintype.card τ)) *
      Fintype.card (π → α) := by
  apply (union_est _ _ _ _ (stall_exists P good room) (stalled_est P x r test)).trans
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_finset,Fintype.card_embedding_eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _))

end
end TernaryLWE.Extension.First
