import PointedHoles

/-! A sparse order-two defect forces concentration at a high-degree
vertex, uniformly over the choices made after seeing the sample. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

open Filter

variable {n m q k C : ℕ} [Fact (Nat.Prime q)]

def Concentrates (H : Family (Fin n)) (k C : ℕ)
    (c : Table (Fin n) (Fin m) (ZMod q)) :=
  ∃ z ∈ hubs c, pointCost k C*n < (pointed H k z).card ∧
    C*n^(k-1) < (through H z).card

def SparseException (k C : ℕ) (A : Fin m → Fin n → ZMod q) :=
  ∃ H : Family (Fin n), H.card ≤ n^k ∧ (∀ U ∈ H, U.card = k+3) ∧
    ∃ y x c, (∀ i, x i ≠ 0) ∧ Fall (survives H (k+3) (radius n k)) A y x 2 c ∧
      100000000*(edges c).card ≤ n^2 ∧ ¬ Concentrates H k C c

theorem sparse_concentration (hk : 2 ≤ k) (hn : 32 ≤ n) (hq : 25 ≤ q)
    (pos : 0 < radius n k) (lg : n^k < radius n k ^ (k+1))
    (room : 3*margin n k*n^2 < ((n/4)^3+1023)/1024)
    {A : Fin m → Fin n → ZMod q} (good : TensorGood A)
    (clean : ¬BadStar (holeCost k+pointCost k C) A) : ¬SparseException k C A := by
  rintro ⟨H,hm,all,y,x,c,hx,h,sparse,no⟩
  have th := thick_survives all pos (by
    rw [show k+3-2=k+1 by omega]; exact hm.trans_lt lg)
  have six : (6 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 6).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  have sp := h.spread six hx th good (by rw [Fintype.card_fin]; exact room) (by omega)
  have hit := hubs_hit h hn hk six hx th good sparse
  obtain ⟨z,hz,S,_,_,_,fail⟩ := pair_cover h sp hx hn hit (hubs_small h hn sparse) clean
  have many : pointCost k C*n < (pointed H k z).card :=
    lt_of_not_ge (fun few => fail (cover_at hk hm all pos lg few S))
  exact no ⟨z,hz,many,lt_of_not_ge (fun cap => many.not_ge (pointed_count hk all pos cap))⟩

theorem sparse_rare {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) {k : ℕ} (hk : 2 ≤ k) (C a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (SparseException (m:=m n) (n:=n) (q:=q n) k C) ≤
        Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  filter_upwards [tensor_law hκ q m law samples (a+1),
    star_rare hκ q m law samples (holeCost k+pointCost k C) (a+1),
    room_law k,modulus_sizes hκ hH law,eventually_ge_atTop 32] with n first second room field hn
  obtain ⟨rp,lg,_,rd⟩ := room
  have split : count (SparseException (m:=m n) (n:=n) (q:=q n) k C) ≤
      count (fun A : Fin (m n) → Fin n → ZMod (q n) => ¬TensorGood A) +
      count (BadStar (m:=m n) (n:=n) (q:=q n) (holeCost k+pointCost k C)) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases ok : TensorGood A
    · by_cases bad : BadStar (holeCost k+pointCost k C) A
      · simp [ok,bad]; split_ifs <;> omega
      simp [sparse_concentration hk hn field.1 rp lg rd ok bad]
    simp [ok]; split_ifs <;> omega
  have joint := Nat.mul_le_mul_left (n^(a+1)) split
  rw [mul_add] at joint
  have total := joint.trans (Nat.add_le_add first second)
  rw [← two_mul, pow_succ,mul_comm (n^a),mul_assoc] at total
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ n)).trans total

def SparsePair (k : ℕ) (A : Fin m → Fin n → ZMod q) :=
  ∃ H : Family (Fin n), H.card ≤ n^k ∧ (∀ U ∈ H, U.card = (k+1)+3) ∧
    ∃ y x c, (∀ i, x i ≠ 0) ∧ Fall (survives H ((k+1)+3) (radius n (k+1))) A y x 2 c ∧
      100000000*(edges c).card ≤ n^2

lemma sparse_included (hn : 1 ≤ n) {A : Fin m → Fin n → ZMod q}
    (bad : SparsePair k A) : SparseException (k+1) 1 A := by
  obtain ⟨H,hm,all,y,x,c,hx,h,sparse⟩ := bad
  refine ⟨H,hm.trans (Nat.pow_le_pow_right hn (Nat.le_succ k)),all,y,x,c,hx,h,sparse,?_⟩
  rintro ⟨z,_,_,lt⟩
  rw [Nat.add_sub_cancel,one_mul] at lt
  exact lt.not_ge ((Finset.card_filter_le _ _).trans hm)

theorem gap_sparse_rare {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (SparsePair (m:=gapSamples n) (n:=n) (q:=q n) k) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) := by
  filter_upwards [sparse_rare hκ q gapSamples law gap_law (show 2 ≤ k+1 by omega) 1 a,
    eventually_ge_atTop 1] with n est hn
  exact (Nat.mul_le_mul_left _ (count_le (fun _ bad => sparse_included hn bad))).trans est

end
end TernaryLWE.Extension.First
