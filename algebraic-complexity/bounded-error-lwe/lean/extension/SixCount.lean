import HalfBlocks

/-! Uniform count of missing six-sets from the total load of the
marks. The bound also applies when the marks depend on the input. -/
namespace TernaryLWE.Extension.Homogeneous
open scoped Classical
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : ι → σ → F} {b : ι → F} {x : σ → F} {L : Finset σ → Prop}
    {d s B : ℕ} {T U : Finset σ}

variable {n k p : ℕ}

def missing (L : Finset σ → Prop) :=
  (Finset.univ.powersetCard 6).filter (fun U => ¬L U)

def extendSix (W : Finset σ) :=
  (Finset.univ.powersetCard 6).filter (fun T => W ⊆ T)

lemma six_count (W : Finset (Fin n)) :
    (extendSix W).card ≤ n^(6-W.card) := by
  let M := (Finset.univ : Finset (Fin n)).powersetCard (6-W.card)
  have bd : M.card ≤ n^(6-W.card) := by
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  apply le_trans _ bd
  apply Finset.card_le_card_of_injOn (fun T => T \ W)
  · intro T ht
    obtain ⟨len,inc⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_sdiff_of_subset inc,(Finset.mem_powersetCard.mp len).2]⟩
  intro T ht V hv e
  change T \ W = V \ W at e
  have eq := congrArg (· ∪ W) e
  rwa [Finset.sdiff_union_of_subset (Finset.mem_filter.mp ht).2,
    Finset.sdiff_union_of_subset (Finset.mem_filter.mp hv).2] at eq

def sixCost (k p : ℕ) := 2^(p+3)*(2*loss p)^6*(2*loss p)^(k-2)

theorem missing_bound {H : Family (Fin n)} (hk : 2 ≤ k) (pad : k+1 ≤ p)
    (hm : H.card ≤ n^k) (all : ∀ U ∈ H, U.card = p+3) (pos : 0 < radius n p) :
    (missing (survives H (p+3) (radius n p))).card ≤ sixCost k p*n^2 := by
  let R := radius n p
  let C := 2*loss p
  have cp : 0 < C := by unfold C loss; positivity
  have up : n ≤ C*R := by
    have h := (Nat.div_lt_iff_lt_mul (by unfold loss; positivity : 0 < loss p)).mp
      (show n / loss p < R+1 by exact Nat.lt_succ_self _)
    have h' := Nat.mul_le_mul_right (loss p) (show R+1 ≤ 2*R by unfold R; omega)
    exact h.le.trans (h'.trans_eq (by unfold C; ring))
  have mass : ∑ W : Finset (Fin n), loads H W = H.card*2^(p+3) := by
    unfold loads
    simp only [Finset.card_filter]
    rw [Finset.sum_comm,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro W hw
    have eq : Finset.univ.filter (fun U : Finset (Fin n) => U ⊆ W) = W.powerset := by
      ext U; simp
    rw [Finset.sum_boole,eq,Finset.card_powerset,all _ hw,Nat.cast_id]
  let D := Finset.univ.filter (fun W : Finset (Fin n) =>
    W.card ≤ 6 ∧ R^(p+3-W.card) ≤ loads H W)
  let M := missing (survives H (p+3) R)
  have sub : M ⊆ D.biUnion extendSix := by
    intro T ht
    obtain ⟨h,no⟩ := Finset.mem_filter.mp ht
    unfold survives at no
    push Not at no
    obtain ⟨W,inc,large⟩ := no
    have le := (Finset.card_le_card inc).trans_eq (Finset.mem_powersetCard.mp h).2
    exact Finset.mem_biUnion.mpr ⟨W,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le,large⟩,
      Finset.mem_filter.mpr ⟨h,inc⟩⟩
  have cell (W) (hw : W ∈ D) :
      (extendSix W).card * R^(k-2) ≤ loads H W * C^6 := by
    obtain ⟨lo,hi⟩ := (Finset.mem_filter.mp hw).2
    calc
      _ ≤ (C*R)^(6-W.card)*R^(k-2) :=
        Nat.mul_le_mul_right _ ((six_count _).trans (Nat.pow_le_pow_left up _))
      _ = R^(6-W.card+(k-2))*C^(6-W.card) := by rw [pow_add,mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul ((Nat.pow_le_pow_right pos (by omega :
        6-W.card+(k-2) ≤ p+3-W.card)).trans hi) (Nat.pow_le_pow_right cp (by omega))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < R^(k-2) by exact pow_pos pos _)
  calc
    M.card * R^(k-2) ≤ (∑ W ∈ D, (extendSix W).card)*R^(k-2) :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    _ ≤ (∑ W ∈ D, loads H W)*C^6 := by
      rw [Finset.sum_mul,Finset.sum_mul]
      exact Finset.sum_le_sum cell
    _ ≤ (∑ W, loads H W)*C^6 := Nat.mul_le_mul_right _
      (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
    _ = H.card*2^(p+3)*C^6 := by rw [mass]
    _ ≤ n^k*2^(p+3)*C^6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
    _ = n^2*n^(k-2)*2^(p+3)*C^6 := by rw [← pow_add,Nat.add_sub_of_le hk]
    _ ≤ n^2*(C*R)^(k-2)*2^(p+3)*C^6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)))
    _ = sixCost k p*n^2*R^(k-2) := by unfold sixCost C; rw [mul_pow (2*loss p)]; ring

end
end TernaryLWE.Extension.Homogeneous
