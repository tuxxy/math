import TernaryLWEDense

/-! A fixed-size counting argument for the sparse tripartite witness.
There is no concentration assumption. A forbidden set contains p+1
edges at some vertex inside one set of at most D blocks. -/
namespace TernaryLWE
open Finset
noncomputable section

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype β] [DecidableEq β] in
/-- Count completions of all forbidden subsets. -/
theorem avoid (J : Finset β) (sets : β → Finset α) (m p L : ℕ)
    (small : ∀ j ∈ J, (sets j).card ≤ L)
    (room : J.card * (L.choose (p+1) * (Fintype.card α - (p+1)).choose (m-(p+1))) <
      (Fintype.card α).choose m) :
    ∃ W : Finset α, W.card = m ∧ ∀ j ∈ J, (W ∩ sets j).card ≤ p := by
  let extend := fun S : Finset α =>
    ((univ \ S).powersetCard (m-(p+1))).image (fun V => S ∪ V)
  let bad := fun j => ((sets j).powersetCard (p+1)).biUnion extend
  have bound (j) (hj : j ∈ J) : (bad j).card ≤
      L.choose (p+1) * (Fintype.card α - (p+1)).choose (m-(p+1)) := by
    refine (card_biUnion_le_card_mul _ extend ((Fintype.card α - (p+1)).choose (m-(p+1)))
      ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro S hs
      unfold extend
      apply card_image_le.trans
      rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,
        (mem_powersetCard.mp hs).2]
    · rw [card_powersetCard]
      exact Nat.choose_le_choose _ (small j hj)
  have strict : (J.biUnion bad).card < ((univ : Finset α).powersetCard m).card := by
    rw [card_powersetCard,card_univ]
    exact (card_biUnion_le_card_mul J bad _ bound).trans_lt room
  obtain ⟨W,hw,out⟩ := exists_mem_notMem_of_card_lt_card strict
  have wm := (mem_powersetCard.mp hw).2
  refine ⟨W,wm,fun j hj => ?_⟩
  by_contra! h
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq h
  obtain ⟨sw,ss⟩ := subset_inter_iff.mp sub
  apply out
  apply mem_biUnion.mpr
  refine ⟨j,hj,mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨ss,sz⟩,?_⟩⟩
  refine mem_image.mpr ⟨W \ S,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset sw⟩
  · exact fun _ hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  · rw [card_sdiff_of_subset sw,wm,sz]

abbrev Vertices (l : ℕ) := Fin 3 × Fin l
abbrev Edges (l : ℕ) := Fin 3 → Fin l

def room (l D m p : ℕ) : Prop :=
  ((blocks (Vertices l) D).card * (3*l)) *
    ((D^2).choose (p+1) * (l^3-(p+1)).choose (m-(p+1))) < (l^3).choose m

theorem sparse_width (l D m p : ℕ) (fits : room l D m p) :
    ∃ rows : Fin m ↪ Edges l, width (triple (denseEdge rows)) D p := by
  let J := blocks (Vertices l) D ×ˢ (univ : Finset (Vertices l))
  let allEdges : Edges l ↪ (Fin (2+1) → Fin l) := Function.Embedding.refl _
  let sets := fun j : Finset (Vertices l) × Vertices l =>
    incident (triple (denseEdge allEdges)) j.1 j.2
  have small : ∀ j ∈ J, (sets j).card ≤ D^2 := by
    intro j hj
    exact dense_width allEdges (by omega) D _ (mem_filter.mp (mem_product.mp hj).1).2 _
  have ok : J.card * ((D^2).choose (p+1) *
      (Fintype.card (Edges l)-(p+1)).choose (m-(p+1))) < (Fintype.card (Edges l)).choose m := by
    simpa [J,room,Vertices,Edges] using fits
  obtain ⟨W,wm,good⟩ := avoid J sets m p (D^2) small ok
  let f := (Fintype.equivFinOfCardEq (show Fintype.card ↥W = m by simpa using wm)).symm
  let rows : Fin m ↪ Edges l := f.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨rows,?_⟩
  intro T dt c
  have jmem : (T,c) ∈ J := mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,dt⟩,mem_univ _⟩
  apply le_trans _ (good (T,c) jmem)
  apply card_le_card_of_injOn rows _ rows.injective.injOn
  intro i hi
  refine mem_inter.mpr ⟨(f i).property,?_⟩
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,hc⟩

abbrev SparseVars (l p b : ℕ) := Vertices l × Fin p × Fin b

theorem sparse_exact (q : ℕ) [Fact (Nat.Prime q)] (m l b D t p : ℕ)
    (hq : q = 2*t+3) (hb : b ≠ 0) (lb : m ≤ q^b) (fits : room l D m p) :
    ∃ A : Fin m → SparseVars l p b → ZMod q, ExactThrough A t D := by
  let K := GaloisField q b
  let : Fintype K := Fintype.ofFinite K
  let : CharP (ZMod q) (Fintype.card (ZMod q)) := by rw [ZMod.card]; infer_instance
  let B : Module.Basis (Fin b) (ZMod q) K :=
    Module.finBasisOfFinrankEq _ _ (GaloisField.finrank q hb)
  obtain ⟨label⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card K by
      rw [Fintype.card_fin,field_card B,ZMod.card]; exact lb)
  obtain ⟨rows,hrows⟩ := sparse_width l D m p fits
  exact ⟨_,witness_exact B label _ (by rw [ZMod.card]; exact hq) hrows⟩

end
end TernaryLWE
