import FaceTensor

/-! Saturation controls all missing triples at a surviving face.
Consequently a top-layer cancellation cannot be localized on a small
set of variables, even after holding one active shift fixed. -/
namespace TernaryLWE.Extension
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {f g : FaceFn σ F} {p : MvPolynomial σ F}

def dead (L : Finset σ → Prop) (T : Finset σ) (l : ℕ) :=
  (Finset.univ.powersetCard l).filter (fun V => ¬L (T ∪ V))

theorem dead_bound (th : Thick L s B) (l : ℕ) (T : Finset σ)
    (live : L T) (small : T.card + l ≤ s) :
    (dead L T l).card ≤ l * B * Fintype.card σ ^ (l-1) := by
  induction l generalizing T with
  | zero => simp [dead,live]
  | succ l ih =>
    let Fm (i : σ) := if L (insert i T) then dead L (insert i T) l
      else (Finset.univ : Finset σ).powersetCard l
    have inc : dead L T (l+1) ⊆ Finset.univ.biUnion
        (fun i => (Fm i).image (insert i)) := by
      intro V hv
      obtain ⟨len,miss⟩ := Finset.mem_filter.mp hv
      have card := (Finset.mem_powersetCard.mp len).2
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
      refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨V.erase i,?_,Finset.insert_erase hi⟩⟩
      have h : V.erase i ∈ (Finset.univ : Finset σ).powersetCard l :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_erase_of_mem hi,card]; omega⟩
      unfold Fm
      split
      · exact Finset.mem_filter.mpr ⟨h,by
          rw [Finset.insert_union,← Finset.union_insert,Finset.insert_erase hi]
          exact miss⟩
      exact h
    let n := Fintype.card σ
    have h₁ (i : σ) : ((Fm i).image (insert i)).card ≤
        l*B*n^(l-1) + (if i ∈ blocked L T then 1 else 0)*n^l := by
      apply Finset.card_image_le.trans
      unfold Fm
      split
      next h => exact (ih _ h (by have := Finset.card_insert_le i T; omega)).trans (Nat.le_add_right _ _)
      next h =>
        have mem : i ∈ blocked L T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        rw [ite_eq_left mem,one_mul,Finset.card_powersetCard,Finset.card_univ]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
    apply ((Finset.card_le_card inc).trans Finset.card_biUnion_le).trans
    apply (Finset.sum_le_sum (fun i _ => h₁ i)).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.sum_mul,
      Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ,
      Nat.cast_id,Nat.add_sub_cancel]
    have hb := th.few T live (by omega)
    apply (Nat.add_le_add_left (Nat.mul_le_mul_right (n^l) hb) _).trans
    change n * (l*B*n^(l-1)) + B*n^l ≤ (l+1)*B*n^l
    cases l with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel,pow_succ]; exact le_of_eq (by ring)

variable {r w : ℕ} {T : Finset σ} {c : Table σ ι F}

lemma fresh_triple (th : Thick L s B) (dist : Distance A r w)
    (room : 3*B*(Fintype.card σ)^2 < w) (live : L T) (sm : T.card+3 ≤ s)
    {e : ι → F} (ne : e ≠ 0) {S : Finset σ} (hs : S.card < r) :
    ∃ i j k, i ∉ S ∧ j ∉ S ∧ k ∉ S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      entry A e i j k ≠ 0 ∧ L (insert i (insert j (insert k T))) := by
  have fail : ¬triples A e S ⊆ dead L T 3 := by
    intro inc
    exact room.not_ge (((dist e ne S hs).trans (Finset.card_le_card inc)).trans
      (dead_bound th _ T live sm))
  obtain ⟨V,hv,out⟩ := Finset.not_subset.mp fail
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk,rfl,val⟩ := (Finset.mem_filter.mp hv).2
  refine ⟨i,j,k,hi,hj,hk,ij,ik,jk,val,?_⟩
  by_contra miss
  apply out
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    by simp [ij,ik,jk]⟩,by simpa [Finset.union_insert] using miss⟩

/-- After excluding any small set of variables, a nonzero shift has
another active shift involving one to three fresh variables. -/
def Spread (r : ℕ) (c : Table σ ι F) :=
  ∀ T, c T ≠ 0 → ∀ S : Finset σ, T ⊆ S → S.card < r →
    ∃ V, c V ≠ 0 ∧ V ≠ T ∧ V ∩ S ⊆ T ∧ (V \ T).card ≤ 3

theorem Fall.spread (h : Fall L A b x d c) (six : (6:F) ≠ 0) (hx : ∀ i, x i ≠ 0)
    (th : Thick L s B) (dist : Distance A r w) (room : 3*B*(Fintype.card σ)^2 < w)
    (sm : d+3 ≤ s) : Spread r c := by
  intro T nt S sub hs
  obtain ⟨live,len⟩ := h.layer T nt
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk,val,ok⟩ :=
    fresh_triple th dist room live (by omega) nt hs
  obtain ⟨V,ne,hv,nv⟩ := h.coupled six hx nt (fun a => hi (sub a))
    (fun a => hj (sub a)) (fun a => hk (sub a)) ij ik jk val ok
  refine ⟨V,nv,ne,?_,?_⟩
  · intro l hl
    obtain ⟨a,u⟩ := Finset.mem_inter.mp hl
    have hh := hv a
    simp only [Finset.mem_insert] at hh
    rcases hh with rfl|rfl|rfl|h' <;> first | contradiction | assumption
  have inc : V \ T ⊆ ({i,j,k} : Finset σ) := by
    intro l hl
    obtain ⟨a,u⟩ := Finset.mem_sdiff.mp hl
    simpa [u] using hv a
  exact (Finset.card_le_card inc).trans (by simp [ij,ik,jk])

end
end TernaryLWE.Extension
