import TernaryLWERandomRank

/-! Uniform row-count bounds with explicit finite dimension constraints.
The label degree c and packing degree b serve different purposes. -/
namespace TernaryLWE
open Ext
noncomputable section

variable {ι β σ : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype σ] [DecidableEq σ] {m n M b c p D t : ℕ}

omit [Fintype β] [DecidableEq ι] in
theorem width_sub {e : Fin M → Fin 3 → β} (h : width (triple e) D p)
    (f : ι ↪ Fin M) : width (triple (e ∘ f)) D p := by
  intro T dt v
  apply le_trans _ (h T dt v)
  apply Finset.card_le_card_of_injOn f _ f.injective.injOn
  intro i hi
  obtain ⟨ha,hv⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩,hv⟩

theorem random_rank (q : ℕ) [Fact (Nat.Prime q)] [Nonempty β]
    (hq : q = 2*t+3) (hb : b ≠ 0) (hc : c ≠ 0) (hp : p ≠ 0)
    (labelSpace : Fintype.card ι ≤ q^c)
    (space : Fintype.card β * (p*c) * b ≤ Fintype.card σ)
    (e : ι → Fin 3 → β) (few : width (triple e) D p) :
    q^b * count (fun A : ι → σ → ZMod q => ¬ExactThrough A t D) ≤
      (cost q (Fintype.card σ) (Fintype.card ι) D + 2) * Fintype.card (ι → σ → ZMod q) := by
  let : CharP (ZMod q) (Fintype.card (ZMod q)) := by rw [ZMod.card]; infer_instance
  let : ExpChar (GaloisField q b) (Fintype.card (ZMod q)) := by rw [ZMod.card]; infer_instance
  let : Fintype (GaloisField q c) := Fintype.ofFinite _
  let : Fintype (GaloisField q b) := Fintype.ofFinite _
  let : DecidableEq (GaloisField q b) := Classical.typeDecidableEq _
  let B := Module.finBasisOfFinrankEq (ZMod q) (GaloisField q b) (GaloisField.finrank q hb)
  let C := Module.finBasisOfFinrankEq (ZMod q) (GaloisField q c) (GaloisField.finrank q hc)
  obtain ⟨label⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (GaloisField q c) by
      rw [field_card C,ZMod.card]; exact labelSpace)
  let τ := β × Fin p × Fin c
  let : Nonempty τ := ⟨(Classical.arbitrary β,⟨0,by omega⟩,⟨0,by omega⟩)⟩
  let rem := Fintype.card σ - Fintype.card β * (p*c) * b
  let slots : (τ × Fin b) ⊕ Fin rem ≃ σ := Fintype.equivOfCardEq (by
    simp only [τ,rem,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega)
  let r : Fin b := ⟨0,by omega⟩
  have card : Fintype.card (ZMod q) = 2*t+3 := by rw [ZMod.card]; exact hq
  let A := witness C label (triple e) p
  have h : ExactThrough (pad (firstSlot slots r) ∘ A) t D := by
    apply pad_exact (firstSlot slots r) A card _ _ (witness_dirs C label e few)
    · intro i
      exact Finset.card_image_le.trans (by simp)
    · intro i j hj
      simp [A,witness,hj]
  have result := packed_rank slots B r card A h
  rwa [ZMod.card] at result

/-- Finite sufficient inequalities for a common cap at every dimension
from n/4 to n, including the augmented sample law. -/
def Fits (q n m D b c : ℕ) : Prop :=
  b ≠ 0 ∧ c ≠ 0 ∧ m+n ≤ q^c ∧
  ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β), Nonempty β ∧
    ∃ (p : ℕ) (e : Fin (m+n) → Fin 3 → β), p ≠ 0 ∧
      Fintype.card β * (p*c) * b ≤ n/4 ∧ width (triple e) D p

theorem dense_fits {q l r : ℕ} (hb : b ≠ 0) (hc : c ≠ 0) (hd : D ≠ 0) (hl : l ≠ 0)
    (hr : r ≤ 2) (lab : m+n ≤ q^c) (rows : m+n ≤ l^(r+1))
    (space : (r+1)*l*(D^r*c)*b ≤ n/4) : Fits q n m D b c := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (m+n)) ≤ Fintype.card (Fin (r+1) → Fin l) by simpa using rows)
  refine ⟨hb,hc,lab,Fin (r+1) × Fin l,inferInstance,inferInstance,⟨(0,⟨0,by omega⟩)⟩,
    D^r,denseEdge f,pow_ne_zero _ hd,?_,dense_width f hr D⟩
  simpa only [Fintype.card_prod,Fintype.card_fin] using space

theorem sparse_fits {q l : ℕ} (hb : b ≠ 0) (hc : c ≠ 0) (hp : p ≠ 0) (hl : l ≠ 0)
    (lab : m+n ≤ q^c) (rows : room l D (m+n) p) (space : 3*l*(p*c)*b ≤ n/4) :
    Fits q n m D b c := by
  obtain ⟨f,hf⟩ := sparse_width l D (m+n) p rows
  refine ⟨hb,hc,lab,Vertices l,inferInstance,inferInstance,⟨(0,⟨0,by omega⟩)⟩,
    p,denseEdge f,hp,?_,hf⟩
  simpa only [Vertices,Fintype.card_prod,Fintype.card_fin] using space

theorem uniform_rank (q : ℕ) [Fact (Nat.Prime q)] (hq : q = 2*t+3)
    (fits : Fits q n m D b c) (lo : n/4 ≤ Fintype.card σ) (hi : Fintype.card σ ≤ n)
    (lim : Fintype.card ι ≤ m+n) :
    q^b * count (fun A : ι → σ → ZMod q => ¬ExactThrough A t D) ≤
      (cost q n (m+n) D + 2) * Fintype.card (ι → σ → ZMod q) := by
  obtain ⟨hb,hc,lab,β,_,_,_,p,e,hp,space,few⟩ := fits
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin (m+n)) by simpa using lim)
  apply (random_rank q hq hb hc hp (lim.trans lab) (space.trans lo) _ (width_sub few f)).trans
  unfold cost
  gcongr

end
end TernaryLWE
