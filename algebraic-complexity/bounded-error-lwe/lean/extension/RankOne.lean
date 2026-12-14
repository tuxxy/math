import Gap

/-! Probability that a fresh outer product belongs to a prescribed
low-dimensional subspace. The pair is sampled from the original field. -/
namespace TernaryLWE.Extension
open Module
open scoped Classical
noncomputable section

abbrev Vec (F : Type) (b : ℕ) := Fin b → F
abbrev Mat (F : Type) (b : ℕ) := Fin b × Fin b → F

variable {F : Type} [Field F] [Fintype F] {b s : ℕ}

def outer (x y : Vec F b) : Mat F b := fun p => x p.1 * y p.2
def fibre (U : Submodule F (Mat F b)) (x : Vec F b) :=
  {y : Vec F b // outer x y ∈ U}

lemma rank_product (U : Submodule F (Mat F b)) {α : Type} [Fintype α]
    (x : α → Vec F b) (lin : LinearIndependent F x) :
    (∏ i, Nat.card (fibre U (x i))) ≤ Fintype.card F ^ finrank F U := by
  let code : ((i : α) → fibre U (x i)) → U := fun y =>
    ⟨∑ i, outer (x i) (y i).val, U.sum_mem (fun i _ => (y i).property)⟩
  have inj : Function.Injective code := by
    intro y z h
    have e : ∑ i, outer (x i) (y i).val = ∑ i, outer (x i) (z i).val :=
      congrArg Subtype.val h
    funext j
    apply Subtype.ext
    funext v
    apply Fintype.linearIndependent_iffₛ.mp lin
      (fun i => (y i).val v) (fun i => (z i).val v) _ j
    ext u
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,outer,mul_comm]
      using congrFun e (u,v)
  have h := Nat.card_le_card_of_injective code inj
  rw [Nat.card_pi, Module.natCard_eq_pow_finrank (K:=F),
    Nat.card_eq_fintype_card (α:=F)] at h
  exact h

lemma heavy_fibres (U : Submodule F (Mat F b)) (small : 8*finrank F U ≤ b^2) :
    count (fun x => Fintype.card F ^ (b/2) < Nat.card (fibre U x)) ≤
      Fintype.card F ^ (b/2) := by
  let T := {x : Vec F b | Fintype.card F ^ (b/2) < Nat.card (fibre U x)}
  obtain ⟨B,sub,span,lin⟩ := exists_linearIndependent F T
  have hl : LinearIndependent F (fun i : B => i.val) := lin
  have qpos : 1 < Fintype.card F := Fintype.one_lt_card
  have upper := rank_product U _ hl
  have lower : (Fintype.card F ^ (b/2)) ^ Fintype.card B ≤
      ∏ i : B, Nat.card (fibre U i.val) := by
    rw [← Finset.card_univ (α := ↥B), ← Finset.prod_const]
    apply Finset.prod_le_prod
    exact fun i _ => (show Fintype.card F ^ (b/2) < Nat.card (fibre U i.val)
      from sub i.property).le
  rw [← pow_mul] at lower
  have lim := (Nat.pow_le_pow_iff_right qpos).mp (lower.trans upper)
  have bound : Fintype.card B ≤ b/2 := by
    by_cases h : b ≤ 1
    · have uu : finrank F U = 0 := by
        have := Nat.pow_le_pow_left h 2
        omega
      by_contra! hbad
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card B)
      have big : 1 < Nat.card (fibre U i.val) := by
        have hh : Fintype.card F ^ (b/2) < Nat.card (fibre U i.val) := sub i.property
        simpa [show b/2 = 0 by omega] using hh
      have prod := Finset.single_le_prod (f:=fun i : B => Nat.card (fibre U i.val))
        (fun j _ => Nat.one_le_of_lt (show Fintype.card F^(b/2) < Nat.card (fibre U j.val)
          from sub j.property)) (Finset.mem_univ i)
      rw [uu,pow_zero] at upper
      exact big.not_ge (prod.trans upper)
    by_contra! more
    have h1 : b ≤ 2*(b/2)+1 := by omega
    have h2 := Nat.mul_le_mul_left (b/2) more
    have h3 := Nat.pow_le_pow_left h1 2
    have pos : 1 ≤ b/2 := by omega
    nlinarith
  let enc : T → Submodule.span F T := fun i => ⟨i.val,Submodule.subset_span i.property⟩
  have inj : Function.Injective enc := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have dim : finrank F (Submodule.span F T) = Fintype.card B := by
    have e := finrank_span_eq_card hl
    rw [show Set.range (fun i : B => i.val) = B by ext x; simp,span] at e
    exact e
  rw [count_eq]
  apply (Nat.card_le_card_of_injective enc inj).trans
  rw [Module.natCard_eq_pow_finrank (K:=F),Nat.card_eq_fintype_card,dim]
  exact Nat.pow_le_pow_right (by omega) bound


lemma pair_count (U : Submodule F (Mat F b)) (small : 8*finrank F U ≤ b^2) :
    count (fun v : Vec F b × Vec F b => outer v.1 v.2 ∈ U) ≤
      2 * Fintype.card F ^ (b + b/2) := by
  let q := Fintype.card F
  let large := fun x => q^(b/2) < Nat.card (fibre U x)
  have size : Fintype.card (Vec F b) = q^b := by simp [Vec,q]
  have sum : count (fun v : Vec F b × Vec F b => outer v.1 v.2 ∈ U) =
      ∑ x, Nat.card (fibre U x) := by
    rw [count_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    unfold fibre
    rw [← count_eq (fun y => outer x y ∈ U),count_sum]
  have h : ∀ x, Nat.card (fibre U x) ≤ q^(b/2)+(if large x then 1 else 0)*q^b := by
    intro x
    by_cases h : large x
    · rw [ite_eq_left h,one_mul,← size]
      exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
        (by rw [Nat.card_eq_fintype_card]; exact Nat.le_add_left _ _)
    · rw [ite_eq_right h,zero_mul,add_zero]
      exact le_of_not_gt h
  rw [sum]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.sum_mul,
    size]
  have aux : (∑ i, if large i then 1 else 0 : ℕ) = count large := by
    rw [count_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : large i <;> simp [h]
  rw [aux]
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right _ (heavy_fibres U small)) _).trans
  unfold q
  exact le_of_eq (by ring)
end
end TernaryLWE.Extension
