import TripleSpread

/-! The leading equation on a six-set is half the sum over its
twenty oriented partitions. Each visible zero sum contains at
least two different unordered partitions with nonzero pairing. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}

variable {c : Table σ ι F} {W : Finset σ}

lemma single_split (th : Thick L s B) (size : W.card = 6) (live : L W)
    (v : ι → F) (h : T ∈ W.powersetCard 3) :
    alt W (col A 0 1 T v) = test L A v (W \ T) := by
  obtain ⟨inc,len⟩ := Finset.mem_powersetCard.mp h
  have card : (W \ T).card = 3 := by rw [Finset.card_sdiff_of_subset inc,size,len]
  have good : L (W \ T) := th.down Finset.sdiff_subset live
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := Finset.card_eq_three.mp card
  have away (u) (mem : u ∈ ({i,j,k} : Finset σ)) : u ∉ T :=
    (Finset.mem_sdiff.mp (eq.symm ▸ mem : u ∈ W \ T)).2
  have e := Finset.sdiff_union_of_subset inc
  rw [eq,Finset.insert_union,Finset.insert_union,Finset.singleton_union] at e
  rw [eq] at good ⊢
  rw [test_entry v ij ik jk good,← e,
      alt_col _ (away i (by simp)) (away j (by simp)) (away k (by simp)) ij ik jk,len]
  simp only [Pi.one_apply]
  ring

theorem six_equation (th : Thick L s B) (size : W.card = 6) (live : L W)
    (layer : ∀ T, c T ≠ 0 → L T ∧ T.card = 3) :
    ∑ T ∈ W.powersetCard 3, pairing L A c T (W \ T) =
      2 * alt W (render A 0 1 c) := by
  let f (T : Finset σ) := test L A (c T) (W \ T)
  have read : alt W (render A 0 1 c) = ∑ T ∈ W.powersetCard 3, f T := by
    change alt W (∑ T, col A 0 1 T (c T)) = _
    rw [map_sum]
    have remove : ∑ T, alt W (col A 0 1 T (c T)) =
        ∑ T ∈ W.powersetCard 3, alt W (col A 0 1 T (c T)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro T _ no
      by_cases z : c T = 0
      · simp [z]
      exact alt_col_miss _ (fun h => no (Finset.mem_powersetCard.mpr ⟨h,(layer _ z).2⟩))
    rw [remove]
    exact Finset.sum_congr rfl (fun T ht => single_split th size live (c T) ht)
  let swap := fun T => W \ T
  have inside (T) (h : T ∈ W.powersetCard 3) : swap T ∈ W.powersetCard 3 := by
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp h
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,by
      unfold swap; rw [Finset.card_sdiff_of_subset sub,size,sz]⟩
  have inv (T) (h : T ∈ W.powersetCard 3) : swap (swap T) = T :=
    Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp h).1
  have flip : (∑ T ∈ W.powersetCard 3, test L A (c (W \ T)) T) =
      ∑ T ∈ W.powersetCard 3, f T := by
    apply Finset.sum_nbij' swap swap inside inside inv inv
    intro T ht
    change test L A (c (swap T)) T = test L A (c (swap T)) (swap (swap T))
    rw [inv _ ht]
  simp only [pairing,Finset.sum_add_distrib,read,flip,two_mul]
  rfl

theorem two_splits (two : (2:F) ≠ 0)
    (zero : ∑ T ∈ W.powersetCard 3, pairing L A c T (W \ T) = 0)
    (h : W ∈ visible L A c) :
    ∃ T ∈ W.powersetCard 3, ∃ U ∈ W.powersetCard 3,
      U ≠ T ∧ U ≠ W \ T ∧ pairing L A c T (W \ T) ≠ 0 ∧ pairing L A c U (W \ U) ≠ 0 := by
  obtain ⟨_,T,V,⟨_,ct,_,cv,dis,_⟩,rfl,nz⟩ := Finset.mem_filter.mp h
  have ne : T ≠ V := by
    rintro rfl
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    exact Finset.disjoint_left.mp dis hi hi
  have ht := Finset.mem_powersetCard.mpr
    (show T ⊆ T ∪ V ∧ T.card = 3 from ⟨Finset.subset_union_left,ct⟩)
  have hv := Finset.mem_powersetCard.mpr
    (show V ⊆ T ∪ V ∧ V.card = 3 from ⟨Finset.subset_union_right,cv⟩)
  have ft : (T ∪ V) \ T = V := by
    rw [Finset.union_comm,Finset.union_sdiff_right,Finset.sdiff_eq_self_of_disjoint dis.symm]
  have fv : (T ∪ V) \ V = T := by
    rw [Finset.union_sdiff_right,Finset.sdiff_eq_self_of_disjoint dis]
  refine ⟨T,ht,?_⟩
  rw [ft]
  by_contra! no
  let f := fun X => pairing L A c X ((T ∪ V) \ X)
  have cut : ∑ X ∈ ({T,V} : Finset (Finset σ)), f X =
      ∑ X ∈ (T ∪ V).powersetCard 3, f X := by
    apply Finset.sum_subset (Finset.insert_subset ht (Finset.singleton_subset_iff.mpr hv))
    intro X hx miss
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
    exact no X hx miss.1 miss.2 nz
  have eq := cut.trans zero
  rw [Finset.sum_insert (by simp [ne]),Finset.sum_singleton] at eq
  have same : f T + f V = 2 * pairing L A c T V := by
    unfold f
    rw [ft,fv,pairing,pairing]
    ring
  exact mul_ne_zero two nz (same.symm.trans eq)

end
end TernaryLWE.Extension.Homogeneous
