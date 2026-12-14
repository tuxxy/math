import Fresh

/-! A shift introducing j new variables can account for at most
n^(3-j) of the nonzero cubic entries that have to be cancelled. -/
namespace TernaryLWE.Extension
open MvPolynomial SemaevLastFall
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {f g : FaceFn σ F} {p : MvPolynomial σ F}

def covers3 (D : Finset σ) :=
  (Finset.univ.powersetCard 3).filter (fun W => D ⊆ W)

theorem cover_bound (D : Finset σ) :
    (covers3 D).card ≤ Fintype.card σ ^ (3-D.card) := by
  let K := (Finset.univ : Finset σ).powersetCard (3-D.card)
  have bd : K.card ≤ Fintype.card σ ^ (3-D.card) := by
    rw [Finset.card_powersetCard,Finset.card_univ]
    exact Nat.choose_le_pow _ _
  apply le_trans _ bd
  apply Finset.card_le_card_of_injOn (fun W => W \ D)
  · intro W hw
    obtain ⟨len,inc⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
      rw [Finset.card_sdiff_of_subset inc,(Finset.mem_powersetCard.mp len).2]⟩
  intro W hw V hv e
  change W \ D = V \ D at e
  have eq := congrArg (· ∪ D) e
  rwa [Finset.sdiff_union_of_subset (Finset.mem_filter.mp hw).2,
    Finset.sdiff_union_of_subset (Finset.mem_filter.mp hv).2] at eq

def near (c : Table σ ι F) (T : Finset σ) :=
  Finset.univ.filter (fun V => c V ≠ 0 ∧ V ≠ T ∧ (V \ T).card ≤ 3)

variable {r w : ℕ} {T : Finset σ} {c : Table σ ι F}

theorem Fall.weight (h : Fall L A b x d c) (six : (6:F) ≠ 0) (hx : ∀ i, x i ≠ 0)
    (th : Thick L s B) (dist : Distance A r w) (sm : d+3 ≤ s) (lt : d < r)
    (nt : c T ≠ 0) :
    w ≤ 3*B*(Fintype.card σ)^2 +
      ∑ V ∈ near c T, (Fintype.card σ)^(3-(V \ T).card) := by
  obtain ⟨live,len⟩ := h.layer T nt
  have sub : triples A (c T) T ⊆ dead L T 3 ∪
      (near c T).biUnion (fun V => covers3 (V \ T)) := by
    intro W hw
    obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk,rfl,val⟩ := (Finset.mem_filter.mp hw).2
    have card : ({i,j,k} : Finset σ).card = 3 := by simp [ij,ik,jk]
    have three := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card⟩
    by_cases ok : L (insert i (insert j (insert k T)))
    · obtain ⟨V,ne,hv,nv⟩ := h.coupled six hx nt hi hj hk ij ik jk val ok
      have inc : V \ T ⊆ ({i,j,k} : Finset σ) := by
        intro l hl
        obtain ⟨a,u⟩ := Finset.mem_sdiff.mp hl
        simpa [u] using hv a
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨V,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nv,ne,(Finset.card_le_card inc).trans_eq card⟩,
          Finset.mem_filter.mpr ⟨three,inc⟩⟩))
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
      ⟨three,by simpa [Finset.union_insert] using ok⟩))
  apply (((dist _ nt _ (len.trans_lt lt)).trans (Finset.card_le_card sub)).trans
    (Finset.card_union_le _ _)).trans
  exact Nat.add_le_add (dead_bound th _ T live (by omega))
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => cover_bound _)))

theorem Fall.many (h : Fall L A b x d c) (sp : Spread r c) (nt : c T ≠ 0) :
    r ≤ d + (near c T).card := by
  have extra (V : ↥(near c T)) : ∃ i, i ∈ V.val ∧ i ∉ T := by
    obtain ⟨nv,ne,_⟩ := (Finset.mem_filter.mp V.property).2
    exact Finset.not_subset.mp (fun inc => ne (Finset.eq_of_subset_of_card_le inc
      (by rw [(h.layer _ nv).2,(h.layer _ nt).2])))
  choose f hf using extra
  let S := T ∪ (near c T).attach.image f
  have sub : T ⊆ S := Finset.subset_union_left
  have large : r ≤ S.card := by
    by_contra! lt
    obtain ⟨V,nv,ne,avoid,sm⟩ := sp T nt S sub lt
    let u : ↥(near c T) := ⟨V,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nv,ne,sm⟩⟩
    have mem : f u ∈ S := Finset.mem_union.mpr (Or.inr
      (Finset.mem_image_of_mem f (Finset.mem_attach _ u)))
    exact (hf u).2 (avoid (Finset.mem_inter.mpr ⟨(hf u).1,mem⟩))
  exact large.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (h.layer _ nt).2.le (Finset.card_image_le.trans_eq Finset.card_attach)))

lemma Fall.positive (h : Fall L A b x d c) (sp : Spread r c) (lt : d < r) : 0 < d := by
  obtain ⟨T,nt⟩ := h.exists_nonzero
  obtain ⟨V,nv,ne,_⟩ := sp T nt T (Finset.Subset.refl _) ((h.layer _ nt).2.trans_lt lt)
  by_contra! z
  exact ne ((Finset.card_eq_zero.mp ((h.layer _ nv).2.trans (Nat.eq_zero_of_le_zero z))).trans
    (Finset.card_eq_zero.mp ((h.layer _ nt).2.trans (Nat.eq_zero_of_le_zero z))).symm)

end
end TernaryLWE.Extension
