import RobustBridge

/-! Any extra order-three cancellation has nonzero individual
pairings on cubically many live six-sets. The ten pairings on each
live six-set still have to sum to zero. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}

variable {n m q k p : ℕ} [Fact (Nat.Prime q)]

def visible (L : Finset σ → Prop) (A : ι → σ → F) (c : Table σ ι F) :=
  (Finset.univ.powersetCard 6).filter (fun W =>
    ∃ T U, tested L T U ∧ T ∪ U = W ∧ pairing L A c T U ≠ 0)

def mute (L : Finset σ → Prop) (A : ι → σ → F) (c : Table σ ι F) (T : Finset σ) :=
  L T ∧ T ∉ visible L A c

omit [Fintype ι] in
lemma triple_live {H : Family (Fin n)} (pad : k+1 ≤ p) (hm : H.card ≤ n^k)
    (pos : 0 < radius n p) (lg : n^p < radius n p ^ (p+1))
    (W : Finset (Fin n)) (len : W.card = 3) : survives H (p+3) (radius n p) W := by
  let R := radius n p
  have sm : R ≤ n := Nat.div_le_self _ _
  have lt : n^(p-1) < R^p := by
    by_contra! h
    apply lg.not_ge
    rw [pow_succ]
    exact (Nat.mul_le_mul h sm).trans_eq (by rw [← pow_succ,Nat.sub_add_cancel (by omega)])
  intro U sub
  have sz := (Finset.card_le_card sub).trans_eq len
  exact ((Finset.card_filter_le _ _).trans hm).trans_lt
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : k ≤ p-1))
      (lt.trans_le (Nat.pow_le_pow_right pos (by omega : p ≤ p+3-U.card))))

lemma unchanged (c : Table σ ι F) (U : Finset σ) (size : U.card = 3) :
    mute L A c U ↔ L U := by
  have out : U ∉ visible L A c := by
    intro mem
    have := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp mem).1).2
    omega
  simp [mute,out]

lemma unchanged_test (c : Table σ ι F) : test (mute L A c) A = test L A := by
  apply LinearMap.ext
  intro v
  funext T
  have eq (h : ι) : row (mute L A c) A T h = row L A T h := by
    by_cases len : T.card = 3
    · simp [row,unchanged c T len,len]
    simp [row,len]
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,eq]

lemma quiet (c : Table σ ι F) (T U : Finset σ) (h : tested (mute L A c) T U) :
    pairing (mute L A c) A c T U = 0 := by
  obtain ⟨ht,ct,hu,cu,apart,live⟩ := h
  rw [pairing,unchanged_test]
  by_contra nz
  apply live.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_union_of_disjoint apart,ct,cu]⟩,
    T,U,⟨ht.1,ct,hu.1,cu,apart,live.1⟩,rfl,nz⟩

lemma muted_count (c : Table σ ι F) :
    (missing (mute L A c)).card ≤ (missing L).card + (visible L A c).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro W hw
  obtain ⟨len,miss⟩ := Finset.mem_filter.mp hw
  by_cases live : L W
  · exact Finset.mem_union_right _ (Classical.byContradiction (fun h => miss ⟨live,h⟩))
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨len,live⟩)

theorem spread_six {A : Fin m → Fin n → ZMod q} {L : Finset (Fin n) → Prop}
    (all : ∀ W, W.card = 3 → L W) (six : (6:ZMod q) ≠ 0)
    (good : twoBlocks A) (hn : 32 ≤ n)
    (c : Table (Fin n) (Fin m) (ZMod q)) (U V : Finset (Fin n)) (cu : U.card = 3)
    (cv : V.card = 3) (nz : pairing L A c U V ≠ 0) :
    cap n ≤ ((missing L).card + (visible L A c).card) * 64 := by
  by_contra! h
  have few := (Nat.mul_le_mul_right 64 (muted_count (L:=L) (A:=A) c)).trans_lt h
  have alive (W) (len : W.card = 3) : mute L A c W :=
    (unchanged c W len).mpr (all _ len)
  have br := bridge_of_blocks alive six few good hn U V (alive _ cu) cu (alive _ cv) cv
  have eq := cross_transfer br (quiet c)
  rw [pairing,unchanged_test] at eq
  exact nz eq

lemma cap_size (hn : 32 ≤ n) : n^3 ≤ 1024000*cap n := by
  have le := Nat.pow_le_pow_left (by omega : n ≤ 10*(n/2/4)) 3
  rw [mul_pow] at le
  unfold cap
  omega

theorem many_six {A : Fin m → Fin n → ZMod q}
    {H : Family (Fin n)} (hk : 2 ≤ k) (pad : k+1 ≤ p) (hm : H.card ≤ n^k)
    (all : ∀ W ∈ H, W.card = p+3) (pos : 0 < radius n p)
    (lg : n^p < radius n p ^ (p+1))
    (room : 3*margin n p*n^2 < ((n/4)^3+1023)/1024)
    (six : (6:ZMod q) ≠ 0) (two : (2:ZMod q) ≠ 0)
    (good : twoBlocks A) (tensor : TensorGood A) (hn : 32 ≤ n)
    (large : 131072000*sixCost k p ≤ n)
    (bad : Extra (survives H (p+3) (radius n p)) A 3) :
    let L := survives H (p+3) (radius n p)
    ∃ c : Table (Fin n) (Fin m) (ZMod q), (∀ T, c T ≠ 0 → L T ∧ T.card = 3) ∧
      (∀ U, L U → U.card = 6 → alt U (render A 0 1 c) = 0) ∧
      n^3 ≤ 131072000*(visible L A c).card := by
  have th := thick_survives all pos (by
    rw [show p+3-2=p+1 by omega]
    exact (hm.trans (Nat.pow_le_pow_right (by omega : 0 < n) (by omega : k ≤ p))).trans_lt lg)
  obtain ⟨c,layer,z,U,V,_,cu,_,cv,nz⟩ := third_witness th six two tensor (by omega)
    (by rw [Fintype.card_fin]; exact room) (by omega) bad
  refine ⟨c,layer,z,?_⟩
  have bound := spread_six (triple_live pad hm pos lg) six good hn c U V cu cv nz
  have miss := missing_bound hk pad hm all pos
  have low := Nat.mul_le_mul_right (n^2) large
  rw [mul_assoc,← pow_succ' n 2] at low
  change 131072000*(sixCost k p*n^2) ≤ n^3 at low
  have := cap_size hn
  omega

end
end TernaryLWE.Extension.Homogeneous
