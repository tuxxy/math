import Boxes

/-! Any nonzero combination of few rows is dense on every disjoint
box. The same row-rank test works for all three axes. -/
namespace TernaryLWE.Extension
open MvPolynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [DecidableEq F] {m n N r t : ℕ}
    {A : Fin m → Fin n → F}

theorem axis_weight (ok : ¬bad r t A) (hr : r ≤ m) (ht : t ≤ N)
    (u : Fin N ↪ Fin n) (c : Fin m → F) (nz : c ≠ 0) (few : (active c).card ≤ r) :
    N-t < count (fun j => ∑ i, c i * A i (u j) ≠ 0) := by
  obtain ⟨S,sub⟩ := enlarge few hr
  let Z := Finset.univ.filter (fun j => ∑ i, c i * A i (u j) = 0)
  by_contra! h
  have part := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun j => ∑ i, c i * A i (u j) = 0)
  have size : Z.card + count (fun j => ∑ i, c i * A i (u j) ≠ 0) = N := by
    rw [count_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
    simpa [Z,Ne] using part
  have big : t ≤ (Z.image u).card := by
    rw [Finset.card_image_of_injective _ u.injective]; omega
  obtain ⟨B,hB,ct⟩ := Finset.exists_subset_card_eq big
  let T : Rows n t := ⟨B,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ct⟩⟩
  apply ok
  refine ⟨S,T,fun i => c i.val,?_,?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    intro e
    exact hi (congrFun e ⟨i,sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩)
  intro j
  obtain ⟨k,hk,e⟩ := Finset.mem_image.mp (hB j.property)
  change ∑ i : S.val, c i.val * A i.val j.val = 0
  rw [← e,Finset.sum_coe_sort S.val (fun i => c i * A i (u k))]
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · exact (Finset.mem_filter.mp hk).2
  · intro l _ hl
    have zero : c l = 0 := by
      by_contra ne
      exact hl (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
    simp [zero]

def axisOf (u : Box (Fin n) N) (j : Fin 3) : Fin N ↪ Fin n :=
  ⟨fun i => u (j,i),fun _ _ h => (Prod.mk.inj (u.injective h)).2⟩

lemma row_weight (ok : ¬bad r t A) (hr : r ≤ m) (rp : 1 ≤ r) (ht : t ≤ N)
    (u : Fin N ↪ Fin n) (i : Fin m) :
    N-t < count (fun j => A i (u j) ≠ 0) := by
  have one : (active (unitRow i : Fin m → F)).card ≤ r := by
    have h : active (unitRow i : Fin m → F) ⊆ {i} := by
      intro l hl
      by_contra ne
      have e : l ≠ i := by simpa using ne
      simp [active,unitRow,e] at hl
    exact (Finset.card_le_card h).trans (by simpa using rp)
  have ne : (unitRow i : Fin m → F) ≠ 0 := by
    intro e
    have := congrFun e i
    simp [unitRow] at this
  simpa [unitRow,Pi.single_apply,ite_mul] using axis_weight ok hr ht u _ ne one

lemma many_fibres {α β : Type} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : α × β → Prop) {a b : ℕ} (first : a ≤ count P)
    (second : ∀ i, P i → b ≤ count (fun j => Q (i,j))) : a*b ≤ count Q := by
  apply (Nat.mul_le_mul_right _ first).trans
  rw [count_sum,count_sum,Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · rw [one_mul]
    simpa only [count_sum] using second i h
  · simp

theorem small_cells (ok : ¬bad r t A) (hr : r ≤ m) (rp : 1 ≤ r) (ht : t ≤ N)
    (u : Box (Fin n) N) (c : Fin m → F) (nz : c ≠ 0) (few : (active c).card ≤ r) :
    (N-t)^3 ≤ count (fun z => cell A c u z ≠ 0) := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp nz
  rw [show (N-t)^3 = (N-t)*((N-t)*(N-t)) by ring]
  apply many_fibres _ _ (row_weight ok hr rp ht (axisOf u 0) l).le
  intro i hi
  apply many_fibres _ _ (row_weight ok hr rp ht (axisOf u 1) l).le
  intro j hj
  let d := fun k => c k * (A k (u (0,i)) * A k (u (1,j)))
  have nd : d ≠ 0 := fun h =>
    mul_ne_zero hl (mul_ne_zero hi hj) (congrFun h l)
  have small : (active d).card ≤ r := by
    apply le_trans _ few
    apply Finset.card_le_card
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e =>
      (Finset.mem_filter.mp hk).2 (by simp [d,e])⟩
  have hv := (axis_weight ok hr ht (axisOf u 2) d nd small).le
  change N-t ≤ count (fun k => ∑ h, d h * A h (u (2,k)) ≠ 0) at hv
  simpa only [cell,entry,d,mul_assoc] using hv

end
end TernaryLWE.Extension
