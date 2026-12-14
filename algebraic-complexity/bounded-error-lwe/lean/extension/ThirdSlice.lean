import RankTail

/-! Count sparse outputs when the third block varies. No independence
between different entries of one matrix slice is assumed. -/
namespace TernaryLWE.Extension
open Module
open scoped Classical
noncomputable section

lemma transfer {D U : Type} [AddCommGroup D] [AddCommGroup U]
    [Fintype D] [Fintype U] (f : D →+ U) (onto : Function.Surjective f)
    (Q : U → Prop) :
    count (fun x => Q (f x)) * Fintype.card U ≤ count Q * Fintype.card D := by
  choose g inv using onto
  let B := {x : D // Q (f x)}
  let C := {y : U // Q y}
  let code : B × U → C × D := fun z =>
    (⟨f z.1.val,z.1.property⟩,z.1.val + g z.2)
  have read (z : B × U) : f (code z).2 - (code z).1.val = z.2 := by
    simp [code,inv]
  have inj : Function.Injective code := by
    intro x y he
    have e : x.2 = y.2 := by rw [← read x, ← read y,he]
    have h : x.1.val + g x.2 = y.1.val + g y.2 := congrArg Prod.snd he
    rw [e] at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) e
  have le := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod,Fintype.card_prod] at le
  rw [count_eq,count_eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact le

variable {F : Type} [Field F] [Fintype F] {b s N k : ℕ}

lemma sparse_count {α : Type} [Fintype α] [DecidableEq α] (F : Type) [Field F] [Fintype F]
    (k : ℕ) :
    count (fun y : α → F => count (fun i => y i ≠ 0) ≤ k) ≤
      2^Fintype.card α * Fintype.card F^k := by
  let D := {y : α → F // count (fun i => y i ≠ 0) ≤ k}
  let A (y : D) : Finset α := Finset.univ.filter (fun i => y.val i ≠ 0)
  have small (y : D) : (A y).card ≤ k := by
    have h := y.property
    rw [count_eq,Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    exact h
  let sets := {S : Finset α // S.card ≤ k}
  let R (S : sets) := ↥S.val → F
  let code : D → Sigma R := fun y => ⟨⟨A y,small y⟩,fun i => y.val i.val⟩
  let read (z : Sigma R) (i : α) := if h : i ∈ z.1.val then z.2 ⟨i,h⟩ else 0
  have inv (y : D) : read (code y) = y.val := by
    ext i
    unfold read
    split
    · rfl
    · rename_i h
      change i ∉ A y at h
      simp [A] at h; exact h.symm
  have inj : Function.Injective code := fun x y h => Subtype.ext (by rw [← inv x,← inv y,h])
  rw [count_eq]
  apply (Nat.card_le_card_of_injective code inj).trans
  rw [Nat.card_sigma]
  have card (S : sets) : Nat.card (R S) ≤ Fintype.card F^k := by
    unfold R
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe]
    exact Nat.pow_le_pow_right (Fintype.card_pos) S.property
  apply (Finset.sum_le_card_nsmul _ _ _ (fun S _ => card S)).trans
  rw [Finset.card_univ,smul_eq_mul,← Fintype.card_finset]
  exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)

def lin (p : Fin s → Pair F b) : Vec F s →ₗ[F] Mat F b :=
  Fintype.linearCombination F (fun i => outer (p i).1 (p i).2)

def slice (p : Fin s → Pair F b) (N : ℕ) :
    (Fin N → Vec F s) →+ (Fin N → ↥(space p)) where
  toFun z j := ⟨lin p (z j),by
    rw [space,← Fintype.range_linearCombination]; exact ⟨z j,rfl⟩⟩
  map_zero' := by ext j; simp
  map_add' := by intros; ext; simp

omit [Fintype F] in
lemma slice_onto (p : Fin s → Pair F b) : Function.Surjective (slice p N) := by
  intro u
  have pre (i : Fin N) : ∃ v, lin p v = (u i).val := by
    have sub : space p ≤ (lin p).range := by rw [lin,Fintype.range_linearCombination,space]
    exact sub (u i).property
  choose z hz using pre
  exact ⟨z,funext (fun i => Subtype.ext (hz i))⟩

def flat {p : Fin s → Pair F b} (y : Fin N → ↥(space p)) :
    Fin N × (Fin b × Fin b) → F := fun j => (y j.1).val j.2

def entries (p : Fin s → Pair F b) (z : Fin N → Vec F s) :=
  count (fun j => flat (p:=p) (slice p N z) j ≠ 0)

lemma slice_count (p : Fin s → Pair F b) (N k : ℕ) :
    count (fun z : Fin N → Vec F s => entries p z ≤ k) *
        Fintype.card F ^ (finrank F (space p) * N) ≤
      (2^(N*(b*b))*Fintype.card F^k) * Fintype.card (Fin N → Vec F s) := by
  let Q : (Fin N → ↥(space p)) → Prop :=
    fun y => count (fun j => flat (p:=p) y j ≠ 0) ≤ k
  have le := transfer (slice p N) (slice_onto p) Q
  rw [Fintype.card_fun (α:=Fin N) (β:=↥(space p)), Fintype.card_fin,
    Module.card_eq_pow_finrank (K:=F),← pow_mul] at le
  apply le.trans
  apply Nat.mul_le_mul_right
  have bound := sparse_count (α:=Fin N × (Fin b × Fin b)) F k
  simp only [Fintype.card_prod,Fintype.card_fin] at bound
  apply le_trans _ bound
  rw [count_eq,count_eq]
  apply Nat.card_le_card_of_injective (fun y => ⟨flat (p:=p) y.val,y.property⟩)
  intro x y h
  apply Subtype.ext
  funext j
  apply Subtype.ext
  funext d
  exact congrFun (Subtype.mk.inj h) (j,d)

end
end TernaryLWE.Extension
