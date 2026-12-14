import CleanSet

/-! Only O_k(n) small sets obstruct complete first-order tests,
even for an adaptively chosen family of up to n^k marks. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable [Fintype σ] [DecidableEq σ] {n k m b N : ℕ}

def holes (H : Family σ) (k R : ℕ) :=
  Finset.univ.filter (fun W : Finset σ =>
    3 ≤ W.card ∧ W.card ≤ 4 ∧ R^(k-1) ≤ loads H W)

def holeCost (k : ℕ) := 2^(k+3)*(2*loss k)^(k-1)

theorem hole_bound {H : Family σ} (hk : 0 < k) (hm : H.card ≤ n^k)
    (all : ∀ U ∈ H, U.card = k+3) (pos : 0 < radius n k) :
    (holes H k (radius n k)).card ≤ holeCost k*n := by
  let R := radius n k
  have up : n ≤ 2*loss k*R := by
    have h := (Nat.div_lt_iff_lt_mul (by unfold loss; positivity : 0 < loss k)).mp
      (show n / loss k < R+1 by exact Nat.lt_succ_self _)
    have h' := Nat.mul_le_mul_right (loss k) (show R+1 ≤ 2*R by unfold R; omega)
    exact h.le.trans (h'.trans_eq (by ring))
  have mass : ∑ W : Finset σ, loads H W = H.card*2^(k+3) := by
    unfold loads
    simp only [Finset.card_filter]
    rw [Finset.sum_comm,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro W hw
    have eq : Finset.univ.filter (fun U : Finset σ => U ⊆ W) = W.powerset := by
      ext U; simp
    rw [Finset.sum_boole,eq,Finset.card_powerset,all _ hw,Nat.cast_id]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < R^(k-1) by exact pow_pos pos _)
  let D := holes H k R
  calc
    D.card*R^(k-1) = ∑ _i ∈ D, R^(k-1) := by simp
    _ ≤ ∑ W ∈ D, loads H W := Finset.sum_le_sum
      (fun W hw => (Finset.mem_filter.mp hw).2.2.2)
    _ ≤ ∑ W : Finset σ, loads H W := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := mass
    _ ≤ n^k*2^(k+3) := Nat.mul_le_mul_right _ hm
    _ = (n*n^(k-1))*2^(k+3) := by rw [← pow_succ',Nat.sub_add_cancel hk]
    _ ≤ (n*(2*loss k*R)^(k-1))*2^(k+3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _))
    _ = holeCost k*n*R^(k-1) := by unfold holeCost; rw [mul_pow (2*loss k)]; ring

theorem clean_live {H : Family σ} (hk : 0 < k) (hm : H.card ≤ n^k)
    (all : ∀ U ∈ H, U.card = k+3) (pos : 0 < radius n k) (lg : n^k < radius n k ^ (k+1))
    (hn : 16 ≤ n) {X : Finset σ} (big : n/4 ≤ X.card) :
    ∃ S ⊆ X, n ≤ shrink (holeCost k)*S.card ∧
      ∀ V ⊆ S, V.card ≤ 4 → survives H (k+3) (radius n k) V := by
  have th := thick_survives all pos (by
    rw [show k+3-2=k+1 by omega]; exact hm.trans_lt lg)
  have size := hole_bound hk hm all pos
  obtain ⟨S,sub,bd,ok⟩ := clean_subset (by
    intro W hw
    obtain ⟨lo,hi,_⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨by omega,hi⟩) size big hn
  refine ⟨S,sub,bd,?_⟩
  intro V inc small U hu
  by_cases sm : U.card ≤ 2
  · exact th.pairs U sm _ (Finset.Subset.refl _)
  have hi := (Finset.card_le_card hu).trans small
  by_contra! h
  exact ok U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,hi,
    (Nat.pow_le_pow_right pos (by omega : k-1 ≤ k+3-U.card)).trans h⟩) (hu.trans inc)

theorem first_active {H : Family (Fin n)} (hk : 0 < k) (hm : H.card ≤ n^k)
    (all : ∀ U ∈ H, U.card = k+3) (pos : 0 < radius n k) (lg : n^k < radius n k ^ (k+1))
    (hn : 16 ≤ n) (room : shrink (holeCost k)*(N*b) ≤ n)
    {A : Fin m → Fin n → F} {y : Fin m → F} {x : Fin n → F}
    (six : (6:F) ≠ 0) (nz : ∀ i, x i ≠ 0) {c : Table (Fin n) (Fin m) F}
    (h : Fall (survives H (k+3) (radius n k)) A y x 1 c) (sp : Spread (n/4) c) :
    LargeActive b N A := by
  let X := Finset.univ.filter (fun i : Fin n => c {i} ≠ 0)
  have onX (V : Finset (Fin n)) (nv : c V ≠ 0) : V ⊆ X := by
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (h.layer V nv).2
    exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nv⟩)
  have big : n/4 ≤ X.card := by
    by_contra! small
    obtain ⟨T,nt⟩ := h.exists_nonzero
    obtain ⟨V,nv,ne,avoid,_⟩ := sp T nt X (onX T nt) small
    rw [Finset.inter_eq_left.mpr (onX _ nv)] at avoid
    exact ne (Finset.eq_of_subset_of_card_le avoid (by rw [(h.layer _ nt).2,(h.layer _ nv).2]))
  obtain ⟨S,inside,bd,good⟩ := clean_live hk hm all pos lg hn big
  refine ⟨S,Nat.le_of_mul_le_mul_left (room.trans bd) (by unfold shrink; positivity),
    fun i => (x i)⁻¹ • c {i},?_,?_⟩
  · intro i hi
    have h' := (Finset.mem_filter.mp (inside hi)).2
    exact smul_ne_zero (inv_ne_zero (nz i)) h'
  intro i hi j hj u hu v hv dis
  apply quartic_cancel h six nz dis
  apply good
  · simp [Finset.insert_subset_iff,hi,hj,hu,hv]
  obtain ⟨ij,iu,iv,ju,jv,uv⟩ := dis
  simp [ij,iu,iv,ju,jv,uv]

end
end TernaryLWE.Extension.First
