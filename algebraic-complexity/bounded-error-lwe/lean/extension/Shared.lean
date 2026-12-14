import Incident

/-! Two different nonzero splits require two different high-load
triples. Two fixed distinct triples can occur together in at most
n² six-sets. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}


variable {c : Table σ ι F} {W : Finset σ} {G : Family σ}

lemma other_split (two : (2:F) ≠ 0) (mem : W ∈ splitSets A c)
    (touch : ∀ X Y : Finset σ, X.card = 3 → Y.card = 3 →
      pairing (fun _ => True) A c X Y ≠ 0 → X ∈ G ∨ Y ∈ G)
    (T : Finset σ) :
    ∃ V ∈ G, V ⊆ W ∧ V ≠ T := by
  obtain ⟨X,hx,Y,hy,ne,diff,nx,ny⟩ := split_twice two mem
  have cw := (Finset.mem_powersetCard.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).1).2
  obtain ⟨ix,cx⟩ := Finset.mem_powersetCard.mp hx
  obtain ⟨iy,cy⟩ := Finset.mem_powersetCard.mp hy
  have sx : (W \ X).card = 3 := by rw [Finset.card_sdiff_of_subset ix,cw,cx]
  have sy : (W \ Y).card = 3 := by rw [Finset.card_sdiff_of_subset iy,cw,cy]
  by_contra! h
  have same : X = T ∨ W \ X = T :=
    (touch _ _ cx sx nx).imp (fun a => h _ a ix) (fun a => h _ a Finset.sdiff_subset)
  have both : Y = T ∨ W \ Y = T :=
    (touch _ _ cy sy ny).imp (fun a => h _ a iy) (fun a => h _ a Finset.sdiff_subset)
  have inv := Finset.sdiff_sdiff_eq_self iy
  rcases same with hx|hx <;> rcases both with hy|hy
  · exact ne (hy.trans hx.symm)
  · exact diff (by rw [hx,← hy,inv])
  · exact diff (hy.trans hx.symm)
  · exact ne (by rw [← inv,hy,← hx,Finset.sdiff_sdiff_eq_self ix])

variable {n m q : ℕ} [Fact (Nat.Prime q)]

lemma both_small {T U : Finset (Fin n)} (hn : 32 ≤ n)
    (ct : T.card = 3) (cu : U.card = 3) (ne : U ≠ T) :
    (extendSix (T ∪ U)).card ≤ n^2 := by
  have strict : T ⊂ T ∪ U := by
    refine ⟨Finset.subset_union_left,fun sub => ne ?_⟩
    exact Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans sub) (by omega)
  have := Finset.card_lt_card strict
  exact (six_count _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem shared_bound {A : Fin m → Fin n → F}
    {c : Table (Fin n) (Fin m) (F)} {T : Finset (Fin n)}
    (two : (2:F) ≠ 0) (hn : 32 ≤ n) (ct : T.card = 3)
    {G : Family (Fin n)} (sz : ∀ V ∈ G, V.card = 3)
    (touch : ∀ X Y : Finset (Fin n), X.card = 3 → Y.card = 3 →
      pairing (fun _ => True) A c X Y ≠ 0 → X ∈ G ∨ Y ∈ G) :
    loads (visible (fun _ => True) A c) T ≤ (exceptions A c).card + G.card*n^2 := by
  let E := visible (fun _ => True) A c
  let B := (G.erase T).biUnion (fun V => extendSix (T ∪ V))
  have small : B.card ≤ G.card*n^2 := by
    refine le_trans (Finset.card_biUnion_le_card_mul _ _ (n^2) ?_)
      (Nat.mul_le_mul_right _ (Finset.card_erase_le))
    intro V h
    obtain ⟨ne,hv⟩ := Finset.mem_erase.mp h
    exact both_small hn ct (sz V hv) ne
  have sub : E.filter (T ⊆ ·) ⊆ exceptions A c ∪ B := by
    intro W h
    obtain ⟨hw,inc⟩ := Finset.mem_filter.mp h
    have le := (Finset.mem_filter.mp hw).1
    by_cases zero : totalSix A c W = 0
    · obtain ⟨V,hv,vw,ne⟩ := other_split two
        (Finset.mem_filter.mpr ⟨hw,zero⟩ : W ∈ splitSets A c) touch T
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨V,Finset.mem_erase.mpr ⟨ne,hv⟩,Finset.mem_filter.mpr ⟨le,Finset.union_subset inc vw⟩⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨le,zero⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left small _))

end
end TernaryLWE.Extension.Homogeneous
