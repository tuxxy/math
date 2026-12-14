import ActiveRate

/-! A linear number of forbidden small sets leaves a linear-size
independent set inside any sufficiently large active set. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable [Fintype σ] [DecidableEq σ] {n C s R : ℕ}

def through (D : Family σ) (i : σ) := D.filter (fun W => i ∈ W)

def cloud (D : Family σ) (i : σ) := (through D i).biUnion id

lemma total_hits (D : Family σ) (h : ∀ W ∈ D, W.card ≤ 4) :
    ∑ i, (through D i).card ≤ 4*D.card := by
  simp only [through,Finset.card_filter]
  rw [Finset.sum_comm]
  simpa [mul_comm] using Finset.sum_le_card_nsmul D (fun W => W.card) 4 h

def penalty (C : ℕ) := 64*(C+1)
def shrink (C : ℕ) := 16*(1+4*penalty C)

theorem clean_subset {D : Family σ} (range : ∀ W ∈ D, 2 ≤ W.card ∧ W.card ≤ 4)
    (cost : D.card ≤ C*n) {X : Finset σ} (many : n/4 ≤ X.card) (hn : 16 ≤ n) :
    ∃ S ⊆ X, n ≤ shrink C*S.card ∧ ∀ W ∈ D, ¬W ⊆ S := by
  let Z := X.filter (fun i => penalty C ≤ (through D i).card)
  have hits : Z.card * penalty C ≤ 4*(C*n) := by
    calc
      _ = ∑ _i ∈ Z, penalty C := by simp
      _ ≤ ∑ i ∈ Z, (through D i).card := Finset.sum_le_sum
        (fun i hi => (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i, (through D i).card := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ _ := (total_hits D (fun W hw => (range _ hw).2)).trans (Nat.mul_le_mul_left _ cost)
  have small : 16*Z.card ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*(C+1) by positivity)
    calc
      _ = Z.card*penalty C := by unfold penalty; ring
      _ ≤ _ := hits.trans (by nlinarith)
  let Y := X \ Z
  have large : n ≤ 16*Y.card := by
    have := Finset.le_card_sdiff Z X
    unfold Y
    omega
  have few (i) (hi : i ∈ Y) : (cloud D i).card ≤ 4*penalty C := by
    obtain ⟨hx,nz⟩ := Finset.mem_sdiff.mp hi
    have cap : (through D i).card < penalty C :=
      lt_of_not_ge (fun ge => nz (Finset.mem_filter.mpr ⟨hx,ge⟩))
    apply (Finset.card_biUnion_le_card_mul (through D i) id 4
      (fun W hw => (range W (Finset.mem_filter.mp hw).1).2)).trans
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ cap.le
  let choices := Y.powerset.filter (fun U => ∀ W ∈ D, ¬W ⊆ U)
  have ok : ∅ ∈ choices := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_⟩
    intro W hw eq
    have := (range W hw).1
    have he := Finset.card_le_card eq
    rw [Finset.card_empty] at he
    omega
  obtain ⟨S,hS,maxS⟩ := Finset.exists_max_image choices Finset.card ⟨∅,ok⟩
  obtain ⟨hs,ind⟩ := Finset.mem_filter.mp hS
  have sub := Finset.mem_powerset.mp hs
  have cover : Y ⊆ S ∪ S.biUnion (cloud D) := by
    intro i hi
    by_cases inside : i ∈ S
    · exact Finset.mem_union.mpr (Or.inl inside)
    have out : insert i S ∉ choices :=
      fun h => (Finset.card_lt_card (Finset.ssubset_insert inside)).not_ge (maxS _ h)
    have bad : ¬∀ W ∈ D, ¬W ⊆ insert i S := fun h =>
      out (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi sub),h⟩)
    push Not at bad
    obtain ⟨W,hw,inc⟩ := bad
    have mem : i ∈ W := by
      by_contra miss
      exact ind W hw (fun j hj => (Finset.mem_insert.mp (inc hj)).resolve_left
        (fun e => miss (e ▸ hj)))
    have ne : (W.erase i).Nonempty := Finset.card_pos.mp (by
      have := (range W hw).1
      rw [Finset.card_erase_of_mem mem]; omega)
    obtain ⟨j,hj⟩ := ne
    obtain ⟨ji,jw⟩ := Finset.mem_erase.mp hj
    have js := (Finset.mem_insert.mp (inc jw)).resolve_left ji
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨j,js,Finset.mem_biUnion.mpr ⟨W,Finset.mem_filter.mpr ⟨hw,jw⟩,mem⟩⟩))
  have card := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le_card_mul S (cloud D) _
      (fun i hi => few _ (sub hi))) _))
  refine ⟨S,sub.trans Finset.sdiff_subset,large.trans ?_,ind⟩
  exact (Nat.mul_le_mul_left 16 card).trans_eq (by unfold shrink; ring)

end
end TernaryLWE.Extension.First
