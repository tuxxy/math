import FirstRank

/-! Why the complete-subset argument cannot simply be repeated at
order two. A permitted family forces every complete set of five-way
tests below even the dimension threshold for unshifted cubes. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable {n k t : ℕ}

theorem blocks (ht : 32 ≤ t) :
    ∃ D : Family (Fin (t^6)), D.card ≤ (t^6)^2 ∧ (∀ U ∈ D, U.card = 5) ∧
      ∀ S : Finset (Fin (t^6)), (∀ U ∈ D, ¬U ⊆ S) → S.card ≤ 4*t^5 := by
  let e : Fin (t^6) ≃ Fin (t^5) × Fin t := Fintype.equivOfCardEq
    (by simp; ring)
  let tag (i : Fin (t^6)) := (e i).1
  let block (j : Fin (t^5)) := Finset.univ.filter (fun i => tag i = j)
  have size (j) : (block j).card ≤ t := by
    have le := Fintype.card_le_of_injective (fun i : ↥(block j) => (e i.val).2) (by
      intro i l eq
      exact Subtype.ext (e.injective (Prod.ext (((Finset.mem_filter.mp i.property).2).trans
        (Finset.mem_filter.mp l.property).2.symm) eq)))
    simpa using le
  let D := Finset.univ.biUnion (fun j => (block j).powersetCard 5)
  refine ⟨D,?_,?_,?_⟩
  · have le := Finset.card_biUnion_le_card_mul Finset.univ
      (fun j => (block j).powersetCard 5) (t^5) (by
        intro j _
        rw [Finset.card_powersetCard]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (size j) _))
    rw [Finset.card_univ,Fintype.card_fin,← pow_add] at le
    rw [← pow_mul]
    exact le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  · intro U hu
    obtain ⟨j,_,mem⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_powersetCard.mp mem).2
  intro S avoid
  have sm (j : Fin (t^5)) : (S.filter (fun i => tag i = j)).card ≤ 4 := by
    by_contra! h
    obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
    apply avoid U _ (sub.trans (Finset.filter_subset _ _))
    refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_powersetCard.mpr ⟨?_,card⟩⟩
    exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (sub hi)).2⟩
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => sm j)
  rw [Finset.sum_card_fiberwise_eq_card_filter] at sum
  simpa [mul_comm] using sum

def supersets (k : ℕ) (U : Finset (Fin n)) :=
  ((Finset.univ \ U).powersetCard (k-2)).image (fun V => U ∪ V)

lemma super_card (U : Finset (Fin n)) : (supersets k U).card = (n-U.card).choose (k-2) := by
  have back (V) (hv : V ∈ (Finset.univ \ U).powersetCard (k-2)) : (U ∪ V) \ U = V := by
    have inc := (Finset.mem_powersetCard.mp hv).1
    ext i
    have imp : i ∈ V → i ∉ U := fun hi => (Finset.mem_sdiff.mp (inc hi)).2
    simp only [Finset.mem_sdiff,Finset.mem_union]; tauto
  rw [supersets,Finset.card_image_of_injOn,Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  intro V hv W hw eq
  exact (back V hv).symm.trans ((congrArg (· \ U) eq).trans (back W hw))

lemma super_many (hk : 2 ≤ k) (hn : 2*(k+5) ≤ n) :
    radius n k ^ (k-2) ≤ (n-5).choose (k-2) := by
  have base : 2*(k-2) ≤ loss k := by
    unfold loss
    have p : 0 < 2^(k+3) := by positivity
    have : k+3 ≤ 2^(k+3)*(k+3) := Nat.le_mul_of_pos_left _ p
    omega
  have up : (k-2)*radius n k ≤ n-5+1-(k-2) := by
    have x := (Nat.mul_le_mul_right (radius n k) base).trans (Nat.mul_div_le n (loss k))
    rw [mul_assoc] at x
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (k-2))
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact ((Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)).trans_eq (mul_pow ..).symm).trans
    ((Nat.pow_le_pow_left up _).trans (Nat.pow_sub_le_descFactorial _ _))

theorem mark_supersets (hk : 2 ≤ k) (hn : 2*(k+5) ≤ n)
    {D : Family (Fin n)} (bd : D.card ≤ n^2) (len : ∀ U ∈ D, U.card = 5) :
    ∃ H : Family (Fin n), H.card ≤ n^k ∧ (∀ U ∈ H, U.card = k+3) ∧
      ∀ V ∈ D, ¬survives H (k+3) (radius n k) V := by
  let H := D.biUnion (supersets k)
  refine ⟨H,?_,?_,?_⟩
  · apply (Finset.card_biUnion_le_card_mul D (supersets k) (n^(k-2)) ?_).trans
    · exact (Nat.mul_le_mul_right _ bd).trans_eq (by rw [← pow_add,Nat.add_sub_of_le hk])
    intro U _
    rw [super_card]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  · intro W hw
    obtain ⟨U,hu,h⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨inc,sz⟩ := Finset.mem_powersetCard.mp hv
    have dis : Disjoint U V := Finset.disjoint_left.mpr
      (fun _ a b => (Finset.mem_sdiff.mp (inc b)).2 a)
    rw [Finset.card_union_of_disjoint dis,len _ hu,sz]
    omega
  intro V hv live
  have small := live V (Finset.Subset.refl _)
  have le : (supersets k V).card ≤ loads H V := by
    apply Finset.card_le_card
    intro W hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨V,hv,hw⟩,?_⟩
    obtain ⟨Z,_,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.subset_union_left
  rw [super_card,len _ hv] at le
  rw [len _ hv,show k+3-5=k-2 by omega] at small
  exact small.not_ge ((super_many hk hn).trans le)

end
end TernaryLWE.Extension.First
