import PairCover

/-! Any sufficiently sparse order-two cancellation has a small vertex
cover. The weighted neighbour estimate supplies the degree threshold. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable {n m q k : ℕ} [Fact (Nat.Prime q)]
    {L : Finset (Fin n) → Prop} {A : Fin m → Fin n → ZMod q}
    {y : Fin m → ZMod q} {x : Fin n → ZMod q} {c : Table (Fin n) (Fin m) (ZMod q)}

def edges (c : Table (Fin n) (Fin m) (ZMod q)) :=
  Finset.univ.filter (fun T => c T ≠ 0)

def hubs (c : Table (Fin n) (Fin m) (ZMod q)) :=
  Finset.univ.filter (fun i => n ≤ 1000000*(through (edges c) i).card)

lemma hubs_small (h : Fall L A y x 2 c) (hn : 32 ≤ n)
    (sparse : 100000000*(edges c).card ≤ n^2) :
    (hubs c).card ≤ n/16 := by
  have hits := total_hits (edges c) (fun W hw =>
    ((h.layer _ (Finset.mem_filter.mp hw).2).2.trans_le (by decide)))
  have cap : (hubs c).card*n ≤ 1000000*(4*(edges c).card) := by
    calc
      _ = ∑ _i ∈ hubs c, n := by simp
      _ ≤ ∑ i ∈ hubs c, 1000000*(through (edges c) i).card :=
        Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
      _ ≤ ∑ i, 1000000*(through (edges c) i).card :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hits
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n)
  rw [mul_right_comm, ← sq]
  omega

lemma from_near {a : Table (Fin n) (Fin m) F} {T V : Finset (Fin n)}
    (hv : V ∈ near a T) : a V ≠ 0 ∧ V ≠ T := by
  obtain ⟨nv,ne,_⟩ := (Finset.mem_filter.mp hv).2
  exact ⟨nv,ne⟩

lemma pair_weight (h : Fall L A y x 2 c) {i z : Fin n} :
    ∑ V ∈ near c {i,z}, n^(3-(V \ {i,z}).card) ≤
      (edges c).card*n + (through (edges c) i).card*n^2 + (through (edges c) z).card*n^2 := by
  let f := fun V : Finset (Fin n) =>
    n + (if i ∈ V then 1 else 0)*n^2 + (if z ∈ V then 1 else 0)*n^2
  have sub : near c {i,z} ⊆ edges c := fun V hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(from_near hv).1⟩
  have bound (V) (hv : V ∈ near c {i,z}) : n^(3-(V \ {i,z}).card) ≤ f V := by
    obtain ⟨nv,ne⟩ := from_near hv
    have card := (h.layer V nv).2
    have cap : 0 < (V \ {i,z}).card := by
      apply Finset.card_pos.mpr
      by_contra! empty
      have inc : V ⊆ {i,z} := Finset.sdiff_eq_empty_iff_subset.mp empty
      exact ne (Finset.eq_of_subset_of_card_le inc (by
        have := Finset.card_insert_le i ({z} : Finset (Fin n))
        rw [Finset.card_singleton] at this; omega))
    have small : n^(3-(V \ {i,z}).card) ≤ n^2 :=
      Nat.pow_le_pow_right (Nat.zero_lt_of_lt i.isLt) (by omega)
    unfold f
    by_cases vi : i ∈ V
    · simp [vi]; split_ifs <;> omega
    by_cases vz : z ∈ V
    · simp [vi,vz]; omega
    have dis : Disjoint V ({i,z} : Finset (Fin n)) := by
      simp [Finset.disjoint_left]; aesop
    simp [Finset.sdiff_eq_self_of_disjoint dis,card,vi,vz]
  apply (Finset.sum_le_sum bound).trans
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
  simp only [f,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.sum_mul,
    Finset.sum_boole,Nat.cast_id,through,le_refl]

lemma mass_floor (hn : 32 ≤ n) {w : ℕ} (wt :
    ((n/4)^3+1023)/1024 ≤ 3*margin n k*n^2 + w) : n^3 ≤ 256000*w := by
  have bd : 768000*margin n k ≤ n := by
    have hh := Nat.mul_div_le n (loss k)
    unfold margin radius
    convert hh using 1
    unfold loss
    ring
  have e : 2*128000*(3*margin n k*n^2) ≤ n^3 := by
    calc
      _ = 768000*margin n k*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ bd
      _ = _ := by ring
  have le := Nat.pow_le_pow_left (by omega : n ≤ 5*(n/4)) 3
  rw [mul_pow] at le
  omega

theorem hubs_hit (h : Fall L A y x 2 c) (hn : 32 ≤ n) (hk : 2 ≤ k)
    (six : (6:ZMod q) ≠ 0) (hx : ∀ i, x i ≠ 0)
    (th : Thick L (k+3) (margin n k)) (good : TensorGood A)
    (sparse : 100000000*(edges c).card ≤ n^2) : PairHit c (hubs c) := by
  intro T nt
  obtain ⟨i,z,_,rfl⟩ := Finset.card_eq_two.mp (h.layer T nt).2
  by_contra! miss
  have low (u) (hu : u ∈ ({i,z} : Finset (Fin n))) :
      1000000 * (through (edges c) u).card * n^2 < n^3 := by
    have lt : 1000000*(through (edges c) u).card < n := lt_of_not_ge
      (fun ge => miss u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ge⟩))
    rw [pow_succ' n 2]
    exact Nat.mul_lt_mul_of_pos_right lt (by positivity)
  have li := low i (by simp)
  have lz := low z (by simp)
  have es := Nat.mul_le_mul_right n sparse
  rw [← pow_succ, show (2:ℕ)+1=3 by decide] at es
  rw [mul_assoc] at li lz es
  have wt := h.weight six hx th good (by omega) (by omega) nt
  rw [Fintype.card_fin] at wt
  have bd := (mass_floor hn wt).trans (Nat.mul_le_mul_left _ (pair_weight h))
  omega

end
end TernaryLWE.Extension.First
