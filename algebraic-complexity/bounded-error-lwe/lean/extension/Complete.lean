import Narrow

/-! When testing at a larger order p, the number of marks remains
bounded by the proof budget n^k. A prescribed live shift of order j
then lies inside a large completely live test set for j < p-k+2. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable [Fintype σ] [DecidableEq σ] {n k p : ℕ}

def heavySets (H : Family σ) (k R : ℕ) :=
  Finset.univ.filter (fun W : Finset σ =>
    R^(k-1) ≤ loads H W)

def padCost (k p : ℕ) := 2^(p+3)*(2*loss p)^(k-1)

theorem heavy_count {H : Family σ} (hk : 0 < k) (hm : H.card ≤ n^k)
    (all : ∀ U ∈ H, U.card = p+3) (pos : 0 < radius n p) :
    (heavySets H k (radius n p)).card ≤ padCost k p*n := by
  let R := radius n p
  have up : n ≤ 2*loss p*R := by
    have h := (Nat.div_lt_iff_lt_mul (by unfold loss; positivity : 0 < loss p)).mp
      (show n / loss p < R+1 by exact Nat.lt_succ_self _)
    have h' := Nat.mul_le_mul_right (loss p) (show R+1 ≤ 2*R by unfold R; omega)
    exact h.le.trans (h'.trans_eq (by ring))
  have mass : ∑ W : Finset σ, loads H W = H.card*2^(p+3) := by
    unfold loads
    simp only [Finset.card_filter]
    rw [Finset.sum_comm,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro W hw
    have eq : Finset.univ.filter (fun U : Finset σ => U ⊆ W) = W.powerset := by
      ext U; simp
    rw [Finset.sum_boole,eq,Finset.card_powerset,all _ hw,Nat.cast_id]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < R^(k-1) by exact pow_pos pos _)
  let D := heavySets H k R
  calc
    D.card*R^(k-1) = ∑ _i ∈ D, R^(k-1) := by simp
    _ ≤ ∑ W ∈ D, loads H W := Finset.sum_le_sum
      (fun W hw => (Finset.mem_filter.mp hw).2)
    _ ≤ ∑ W : Finset σ, loads H W := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := mass
    _ ≤ n^k*2^(p+3) := Nat.mul_le_mul_right _ hm
    _ = (n*n^(k-1))*2^(p+3) := by rw [← pow_succ',Nat.sub_add_cancel hk]
    _ ≤ (n*(2*loss p*R)^(k-1))*2^(p+3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _))
    _ = padCost k p*n*R^(k-1) := by unfold padCost; rw [mul_pow (2*loss p)]; ring

theorem complete_through {n k p j : ℕ} {H : Family (Fin n)}
    (hk : 0 < k) (pad : k+j ≤ p+1) (hm : H.card ≤ n^k)
    (all : ∀ U ∈ H, U.card = p+3) (pos : 0 < radius n p)
    (th : Thick (survives H (p+3) (radius n p)) (p+3) (margin n p))
    (hn : 32 ≤ n) (lt : p < n/4) {T : Finset (Fin n)}
    (live : survives H (p+3) (radius n p) T) (len : T.card = j) :
    ∃ S : Finset (Fin n), Disjoint T S ∧ n ≤ shrink (padCost k p)*S.card ∧
      ∀ V ⊆ T ∪ S, V.card ≤ j+3 → survives H (p+3) (radius n p) V := by
  let R := radius n p
  let L := survives H (p+3) R
  let X := Finset.univ \ (T ∪ blocked L T)
  have bd : 768000*margin n p ≤ n := by
    have hh := Nat.mul_div_le n (loss p)
    unfold margin radius
    convert hh using 1
    unfold loss
    ring
  have large : n/4 ≤ X.card := by
    have hb : (blocked L T).card ≤ margin n p := th.few T live (by omega)
    have hu := Finset.card_union_le T (blocked L T)
    have h := Finset.le_card_sdiff (T ∪ blocked L T) Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at h
    unfold X
    omega
  let D := (heavySets H k R).image (fun W => W \ T)
  obtain ⟨M,small,two,hit⟩ := marks D 2
  have cost : M.card ≤ padCost k p*n :=
    small.trans (Finset.card_image_le.trans (heavy_count hk hm all pos))
  obtain ⟨S,sub,sz,avoid⟩ := clean_subset (fun V hv => by rw [two V hv]; decide)
    cost large (by omega)
  refine ⟨S,Finset.disjoint_left.mpr (fun _ ht hs =>
    (Finset.mem_sdiff.mp (sub hs)).2 (Finset.mem_union_left _ ht)),sz,?_⟩
  intro V inc le U hu
  have inV := hu.trans inc
  have subS : U \ T ⊆ S := by
    intro i hi
    have a := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp (inV a.1)).resolve_left a.2
  by_cases sm : (U \ T).card < 2
  · have subU : U ⊆ (U \ T) ∪ T := by rw [Finset.sdiff_union_self_eq_union]; exact Finset.subset_union_left
    by_cases zero : (U \ T).card = 0
    · rw [Finset.card_eq_zero.mp zero,Finset.empty_union] at subU
      exact live _ subU
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show (U \ T).card = 1 by omega)
    have xi := sub (subS (show i ∈ U \ T by rw [hi]; simp))
    have li : L (insert i T) := by
      by_contra fail
      exact (Finset.mem_sdiff.mp xi).2 (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fail⟩))
    rw [hi,Finset.singleton_union] at subU
    exact li _ subU
  by_contra! h
  have upper := (Finset.card_le_card hu).trans le
  have heavy : U ∈ heavySets H k R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Nat.pow_le_pow_right pos (by omega : k-1 ≤ p+3-U.card)).trans h⟩
  obtain ⟨W,hw,inside⟩ := hit (U \ T) (Finset.mem_image_of_mem _ heavy) (by omega)
  exact avoid _ hw (inside.trans subS)

end
end TernaryLWE.Extension.First
