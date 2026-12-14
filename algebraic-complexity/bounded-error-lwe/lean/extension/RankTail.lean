import RankOne

/-! A rank tail for s random outer products, including the cost of
choosing the positions spanning all the other rows. -/
namespace TernaryLWE.Extension
open Module
open scoped Classical
noncomputable section

abbrev Pair (F : Type) (b : ℕ) := Vec F b × Vec F b
variable {F : Type} [Field F] {b s k : ℕ}

def space {α : Type} (p : α → Pair F b) :=
  Submodule.span F (Set.range (fun i => outer (p i).1 (p i).2))

def subrows (p : Fin s → Pair F b) (S : Rows s k) : S.val → Pair F b :=
  fun i => p i.val

lemma basis_labels (p : Fin s → Pair F b) (room : k ≤ s)
    (low : finrank F (space p) ≤ k) :
    ∃ S : Rows s k, ∀ i, outer (p i).1 (p i).2 ∈ space (subrows p S) := by
  let v := fun i => outer (p i).1 (p i).2
  obtain ⟨α,f,inj,eq,lin⟩ := exists_linearIndependent' F v
  let : Fintype α := Fintype.ofInjective f inj
  have sm : (Finset.univ.image f).card ≤ k := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,← finrank_span_eq_card lin,eq]
    exact low
  obtain ⟨S,sub⟩ := enlarge sm room
  refine ⟨S,?_⟩
  have inc : space p ≤ space (subrows p S) := by
    change Submodule.span F (Set.range v) ≤ _
    rw [← eq]
    apply Submodule.span_mono
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨f a,sub (Finset.mem_image_of_mem f (Finset.mem_univ _))⟩,rfl⟩
  exact fun i => inc (Submodule.subset_span ⟨i,rfl⟩)

variable [Fintype F]

lemma rows_bound (S : Rows s k) (p : S.val → Pair F b) (dim : 8*k ≤ b^2) :
    count (fun v : Pair F b => outer v.1 v.2 ∈ space p) ≤
      2 * Fintype.card F ^ (b + b/2) := by
  have le : finrank F (space p) ≤ Fintype.card ↥S.val :=
    finrank_range_le_card (fun i => outer (p i).1 (p i).2)
  rw [rows_card] at le
  exact pair_count _ (by omega)

lemma fixed_basis_count (S : Rows s k) (dim : 8*k ≤ b^2) :
    count (fun p : Fin s → Pair F b =>
      ∀ i, outer (p i).1 (p i).2 ∈ space (subrows p S)) ≤
      (Fintype.card F^(2*b))^k * (2 * Fintype.card F^(b+b/2))^(s-k) := by
  let U := S.val → Pair F b
  let D := {p : Fin s → Pair F b // ∀ i, outer (p i).1 (p i).2 ∈ space (subrows p S)}
  let W := fun x : U => {v : Pair F b // outer v.1 v.2 ∈ space x}
  let rest := fun x : U => ↥S.valᶜ → W x
  let code : D → Sigma rest := fun p =>
    ⟨subrows p.val S, fun i => ⟨p.val i.val,p.property _⟩⟩
  have inj : Function.Injective code := by
    let recov (x : Sigma rest) (i : Fin s) : Pair F b :=
      if h : i ∈ S.val then x.1 ⟨i,h⟩ else (x.2 ⟨i,Finset.mem_compl.mpr h⟩).val
    have inv (p : D) : recov (code p) = p.val := by
      funext i
      unfold recov
      split <;> rfl
    intro p q eq
    exact Subtype.ext (by rw [← inv p,← inv q,eq])
  rw [count_eq]
  apply (Nat.card_le_card_of_injective code inj).trans
  rw [Nat.card_sigma]
  have each (x : U) : Nat.card (rest x) ≤ (2 * Fintype.card F^(b+b/2))^(s-k) := by
    unfold rest
    rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=↥S.valᶜ),Fintype.card_coe,
      Finset.card_compl,Fintype.card_fin,(Finset.mem_powersetCard.mp S.property).2]
    apply Nat.pow_le_pow_left
    simpa only [count_eq] using rows_bound S x dim
  apply (Finset.sum_le_card_nsmul _ _ _ (fun x _ => each x)).trans
  have dimU : Fintype.card U = (Fintype.card F^(2*b))^k := by
    simp [U, Pair,Vec,(Finset.mem_powersetCard.mp S.property).2,two_mul,pow_add]
  rw [Finset.card_univ, smul_eq_mul, dimU]

theorem rank_count (F : Type) [Field F] [Fintype F] (b s k : ℕ) (room : k ≤ s)
    (dim : 8*k ≤ b^2) :
    count (fun p : Fin s → Pair F b => finrank F (space p) ≤ k) ≤
      2^s * ((Fintype.card F^(2*b))^k * (2 * Fintype.card F^(b+b/2))^(s-k)) := by
  let E := fun (p : Fin s → Pair F b) (S : Rows s k) =>
    ∀ i, outer (p i).1 (p i).2 ∈ space (subrows p S)
  have bound : count (fun p : Fin s → Pair F b => finrank F (space p) ≤ k) ≤
      ∑ p, count (E p) := by
    rw [count_sum]
    apply Finset.sum_le_sum
    intro p _
    split_ifs with h
    · obtain ⟨S,hs⟩ := basis_labels p room h
      exact Four.positive_count (p:=E p) S hs
    · exact Nat.zero_le _
  rw [count_swap] at bound
  apply bound.trans
  apply (Finset.sum_le_card_nsmul _ _ _ (fun S _ => fixed_basis_count (F:=F) S dim)).trans
  rw [Finset.card_univ,smul_eq_mul]
  apply Nat.mul_le_mul_right
  have c := Fintype.card_le_of_injective (fun a : Rows s k => a.val) Subtype.val_injective
  simpa only [Fintype.card_finset,Fintype.card_fin] using c
end
end TernaryLWE.Extension
