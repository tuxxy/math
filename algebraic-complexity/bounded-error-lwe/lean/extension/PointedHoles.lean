import PairWeight

/-! After fixing a centre, all failures witnessed on at most four
coordinates have a linear-size cover. Remaining failures consume
marked sets incident to that centre. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable {n k C : ℕ} {H : Family (Fin n)} {z : Fin n}

def pointed (H : Family (Fin n)) (k : ℕ) (z : Fin n) :=
  Finset.univ.filter (fun I : Finset (Fin n) => I.card = 4 ∧
    radius n k ^ (k-2) ≤ loads H (insert z I))

def pointCost (k C : ℕ) := C*2^(k+3)*(2*loss k)^(k-2)

lemma pointed_count (hk : 2 ≤ k) (all : ∀ U ∈ H, U.card = k+3)
    (pos : 0 < radius n k) (cap : (through H z).card ≤ C*n^(k-1)) :
    (pointed H k z).card ≤ pointCost k C*n := by
  let R := radius n k
  have up : n ≤ 2*loss k*R := by
    have h := (Nat.div_lt_iff_lt_mul (by unfold loss; positivity : 0 < loss k)).mp
      (show n / loss k < R+1 by exact Nat.lt_succ_self _)
    have h' := Nat.mul_le_mul_right (loss k) (show R+1 ≤ 2*R by unfold R; omega)
    exact h.le.trans (h'.trans_eq (by ring))
  have mass : ∑ I : Finset (Fin n), loads H (insert z I) = (through H z).card*2^(k+3) := by
    have eq (I : Finset (Fin n)) : loads H (insert z I) = loads (through H z) I := by
      simp only [loads,through,Finset.filter_filter,Finset.insert_subset_iff]
    simp_rw [eq]
    unfold loads
    simp only [Finset.card_filter]
    rw [Finset.sum_comm,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro W hw
    have eq' : Finset.univ.filter (fun U : Finset (Fin n) => U ⊆ W) = W.powerset := by
      ext U; simp
    rw [Finset.sum_boole,eq',Finset.card_powerset,all _ (Finset.mem_filter.mp hw).1,Nat.cast_id]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < R^(k-2) by exact pow_pos pos _)
  let D := pointed H k z
  calc
    D.card*R^(k-2) = ∑ _i ∈ D, R^(k-2) := by simp
    _ ≤ ∑ I ∈ D, loads H (insert z I) := Finset.sum_le_sum
      (fun I hi => (Finset.mem_filter.mp hi).2.2)
    _ ≤ ∑ I : Finset (Fin n), loads H (insert z I) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := mass
    _ ≤ C*n^(k-1)*2^(k+3) := Nat.mul_le_mul_right _ cap
    _ = C*(n*n^(k-2))*2^(k+3) := by rw [← pow_succ',show k-2+1=k-1 by omega]
    _ ≤ C*(n*(2*loss k*R)^(k-2))*2^(k+3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)))
    _ = pointCost k C*n*R^(k-2) := by unfold pointCost; rw [mul_pow (2*loss k)]; ring

theorem cover_at (hk : 2 ≤ k) (hm : H.card ≤ n^k)
    (all : ∀ U ∈ H, U.card = k+3) (pos : 0 < radius n k)
    (lg : n^k < radius n k ^ (k+1)) (few : (pointed H k z).card ≤ C*n)
    (S : Finset (Fin n)) :
    Covered (holeCost k+C) (survives H (k+3) (radius n k)) {z} S := by
  let R := radius n k
  let D := (holes H k R).image (fun W => W.erase z)
  have bd : D.card ≤ holeCost k*n :=
    Finset.card_image_le.trans (hole_bound (by omega) hm all pos)
  have th := thick_survives all pos (by
    rw [show k+3-2=k+1 by omega]; exact hm.trans_lt lg)
  refine ⟨D ∪ pointed H k z,(Finset.card_union_le _ _).trans ?_,?_,?_⟩
  · rw [add_mul]; exact Nat.add_le_add bd few
  · intro W hw
    rcases Finset.mem_union.mp hw with hh|hh
    · obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨lo,hi,_⟩ := (Finset.mem_filter.mp hv).2
      by_cases m : z ∈ V
      · rw [Finset.card_erase_of_mem m]; omega
      rw [Finset.erase_eq_of_notMem m]; omega
    rw [(Finset.mem_filter.mp hh).2.1]; omega
  intro I _ len miss
  rw [Finset.singleton_union] at miss
  unfold survives at miss
  push Not at miss
  obtain ⟨U,inc,large⟩ := miss
  have lo : 3 ≤ U.card := by
    by_contra! h
    exact large.not_gt (th.pairs _ (by omega : U.card ≤ 2) U (Finset.Subset.refl _))
  by_cases small : U.card ≤ 4
  · have mem : U ∈ holes H k R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo,small,
      (Nat.pow_le_pow_right pos (by omega : k-1 ≤ k+3-U.card)).trans large⟩
    refine ⟨U.erase z,Finset.mem_union_left _ (Finset.mem_image_of_mem _ mem),?_⟩
    intro i hi
    obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hi
    exact (Finset.mem_insert.mp (inc inside)).resolve_left ne
  have hi := Finset.card_insert_le z I
  have sz := Finset.card_le_card inc
  have eq := Finset.eq_of_subset_of_card_le inc (by omega)
  have card : U.card = 5 := by omega
  rw [card,show k+3-5=k-2 by omega,eq] at large
  exact ⟨I,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,len,large⟩),
    Finset.Subset.refl _⟩

end
end TernaryLWE.Extension.First
