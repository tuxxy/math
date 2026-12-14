import SixCount

/-! On two good half blocks, deleting all triples in the shadow of
a small exceptional family of six-sets still gives the two spanning
families needed for cross transfer. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}

variable {n m q : ℕ} [Fact (Nat.Prime q)]

def cap (n : ℕ) := ((n/2/4)^3+1023)/1024

def shadow (D : Family σ) := D.biUnion Finset.powerset

lemma shadow_size (L : Finset σ → Prop) :
    (shadow (missing L)).card ≤ (missing L).card * 64 := by
  apply Finset.card_biUnion_le_card_mul
  intro W hw
  rw [Finset.card_powerset,(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hw).1).2]
  decide

def safeTriples (L : Finset (Fin n) → Prop) (e : Fin (n/2) ↪ Fin n)
    (T : Finset (Fin n)) :=
  Finset.univ.filter (fun W => W.card = 3 ∧ (∀ i ∈ W, i ∈ Set.range e) ∧
    Disjoint W T ∧ W ∉ shadow (missing L))

lemma from_triples {c : ι → F} (h : T ∈ triples A c U) :
    ∃ i j k, i ∉ U ∧ j ∉ U ∧ k ∉ U ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      T = {i,j,k} ∧ entry A c i j k ≠ 0 :=
  (Finset.mem_filter.mp h).2

lemma safe_span {A : Fin m → Fin n → ZMod q} {L : Finset (Fin n) → Prop}
    (all : ∀ W, W.card = 3 → L W) (six : (6:ZMod q) ≠ 0)
    (few : (missing L).card * 64 < cap n)
    (e : Fin (n/2) ↪ Fin n) (good : TensorGood (part A e))
    (T : Finset (Fin n)) (small : T.card < n/2/4) : Detects L A (safeTriples L e T) := by
  intro c zero
  by_contra nz
  let S := Finset.univ.filter (fun i => e i ∈ T)
  have size : S.card ≤ T.card := Finset.card_le_card_of_injOn e
    (fun _ hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h => e.injective h)
  let Y := triples (part A e) c S
  have large : cap n ≤ Y.card := good c nz S (size.trans_lt small)
  have inc : Y.image (Finset.map e) ⊆ shadow (missing L) := by
    intro W hw
    obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk,rfl,val⟩ := from_triples hv
    rw [Finset.map_insert,Finset.map_insert,Finset.map_singleton]
    by_contra miss
    have card : ({e i,e j,e k} : Finset (Fin n)).card = 3 := by simp [ij,ik,jk]
    have out (u) (hu : u ∉ S) : e u ∉ T := fun h =>
      hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have mem : ({e i,e j,e k} : Finset (Fin n)) ∈ safeTriples L e T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,card,?_,?_,miss⟩
      · intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl|rfl|rfl <;> exact Set.mem_range_self _
      simp [Finset.disjoint_left,out _ hi,out _ hj,out _ hk]
    have eq := zero _ mem
    rw [test_entry c (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk) (all _ card)] at eq
    exact mul_ne_zero six val eq
  have bd := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ (Finset.map_injective e)] at bd
  exact few.not_ge (large.trans (bd.trans (shadow_size L)))

omit [Fintype ι] in
lemma avoid_six {X Y : Finset σ} (safe : X ∉ shadow (missing L))
    (size : (X ∪ Y).card = 6) : L (X ∪ Y) := by
  by_contra fail
  apply safe
  exact Finset.mem_biUnion.mpr ⟨X ∪ Y,Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,size⟩,fail⟩,
      Finset.mem_powerset.mpr Finset.subset_union_left⟩

theorem bridge_of_blocks {A : Fin m → Fin n → ZMod q} {L : Finset (Fin n) → Prop}
    (all : ∀ W, W.card = 3 → L W) (six : (6:ZMod q) ≠ 0)
    (few : (missing L).card * 64 < cap n) (good : twoBlocks A) (hn : 32 ≤ n)
    (U V : Finset (Fin n)) (lu : L U) (cu : U.card = 3) (lv : L V) (cv : V.card = 3) :
    Bridge L A U V := by
  obtain ⟨e,f,sep,le,lf⟩ := good
  refine ⟨safeTriples L e U,safeTriples L f V,
    safe_span all six few e le _ (by omega),safe_span all six few f lf _ (by omega),?_,?_,?_⟩
  · intro X hX
    obtain ⟨cx,_,du,safe⟩ := (Finset.mem_filter.mp hX).2
    refine ⟨lu,cu,all _ cx,cx,du.symm,?_⟩
    rw [Finset.union_comm]
    exact avoid_six safe (by rw [Finset.card_union_of_disjoint du,cu,cx])
  · intro Y hY
    obtain ⟨cy,_,dv,safe⟩ := (Finset.mem_filter.mp hY).2
    exact ⟨all _ cy,cy,lv,cv,dv,avoid_six safe (by rw [Finset.card_union_of_disjoint dv,cv,cy])⟩
  intro X hX Y hY
  obtain ⟨cx,xe,_,_⟩ := (Finset.mem_filter.mp hX).2
  obtain ⟨cy,yf,_,safe⟩ := (Finset.mem_filter.mp hY).2
  have dis : Disjoint Y X := by
    apply Finset.disjoint_left.mpr
    intro i iy ix
    obtain ⟨u,eu⟩ := xe _ ix
    obtain ⟨v,fv⟩ := yf _ iy
    exact sep u v (eu.trans fv.symm)
  exact ⟨all _ cy,cy,all _ cx,cx,dis,avoid_six safe (by rw [Finset.card_union_of_disjoint dis,cy,cx])⟩

end
end TernaryLWE.Extension.Homogeneous
