import Shared

/-! A rank-sensitive lower bound on the number of six-sets
exhibiting nontrivial cancellation. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}


lemma cover_visible (A : ι → σ → F) (c : Table σ ι F) :
    (visible (fun _ => True) A c).card ≤ (splitSets A c).card + (exceptions A c).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro W h
  by_cases z : totalSix A c W = 0
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,z⟩)
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,z⟩)

lemma has_split {c : Table σ ι F} (pos : 0 < (splitSets A c).card) :
    ∃ T U, T.card = 3 ∧ U.card = 3 ∧ pairing (fun _ => True) A c T U ≠ 0 := by
  obtain ⟨W,hw⟩ := Finset.card_pos.mp pos
  obtain ⟨_,T,U,⟨_,ct,_,cu,_⟩,_,nz⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hw).1
  exact ⟨T,U,ct,cu,nz⟩

lemma vis_size (A : ι → σ → F) (c : Table σ ι F) :
    ∀ W ∈ visible (fun _ => True) A c, W.card = 6 :=
  fun _ h => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2

variable {n m q t u : ℕ} [Fact (Nat.Prime q)]

theorem rank_spread {A : Fin m → Fin n → ZMod q}
    {c : Table (Fin n) (Fin m) (ZMod q)}
    (two : (2:ZMod q) ≠ 0) (six : (6:ZMod q) ≠ 0) (good : twoBlocks A)
    (hn : 32 ≤ n) (pos : 0 < (splitSets A c).card)
    (room : u + u ≤ cap n) (cost : m*t ≤ u)
    (few : (exceptions A c).card + t*n^2 ≤ u) :
    t*u ≤ (visible (fun _ => True) A c).card * 64 := by
  let E := visible (fun _ => True) A c
  by_contra! h
  have sm : (crowded E t).card < u := by
    by_contra! ge
    exact h.not_ge ((Nat.mul_le_mul_left t ge).trans
      ((mul_comm _ _).le.trans (crowded_bound E (vis_size A c) t)))
  have tiny : (crowded E u).card < t := by
    by_contra! ge
    exact h.not_ge ((Nat.mul_le_mul_right u ge).trans (crowded_bound E (vis_size A c) u))
  have touch := fun X Y cx cy nz => incident_pair (A:=A) (c:=c) (T:=X) (U:=Y) six good hn
    cx cy nz ((Nat.add_le_add_right sm.le _).trans room) ((Nat.add_le_add_right cost _).trans room)
  obtain ⟨X,Y,cx,cy,nz⟩ := has_split pos
  have large : ∃ T, T ∈ crowded E u := by
    rcases touch X Y cx cy nz with h|h
    · exact ⟨X,h⟩
    exact ⟨Y,h⟩
  obtain ⟨T,ht⟩ := large
  obtain ⟨ct,bd⟩ := (Finset.mem_filter.mp ht).2
  have cover := shared_bound (c:=c) (A:=A) two hn ct
    (fun V h => (Finset.mem_filter.mp h).2.1) touch
  have lt := Nat.mul_lt_mul_of_pos_right tiny (show 0 < n^2 from pow_pos (by omega : 0 < n) _)
  exact ((Nat.add_lt_add_left lt _).trans_le few).not_ge (bd.trans cover)

end
end TernaryLWE.Extension.Homogeneous
