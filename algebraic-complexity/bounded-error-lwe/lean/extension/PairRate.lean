import PairSample

/-! The complete pair test holds on every linear-size subset, with any two external endpoints. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

variable [Fintype F] [Fintype K] [DecidableEq K] [Algebra F K]
  [Fintype τ] [DecidableEq τ] [Nontrivial τ] {N b n m a : ℕ}

theorem pair_bound (B : Module.Basis (Fin b) F K)
    {v : τ → Fin m → K} (h : GoodPairs v) (hn : 3 ≤ n)
    (wide : 4*Fintype.card τ ≤ N) (sub : N ≤ n)
    (rows : m ≤ n^3) (field : n^10 ≤ Fintype.card K)
    (S : Finset (Fin n)) :
    n^N * count (fun A : Fin m → Fin n → F => N*b ≤ S.card ∧ PairOn A S) ≤
      Fintype.card (Fin m → Fin n → F) := by
  by_cases size : N*b ≤ S.card
  · obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin N × Fin b) ≤ Fintype.card ↥S by simpa)
    let e : Fin N × Fin b ↪ Fin n := ⟨fun p => (u p).val,fun _ _ h => u.injective (Subtype.ext h)⟩
    let bad := fun y : Fin N → Fin m → K => ¬∃ g : τ ↪ Fin N, GoodPairs (y ∘ g)
    have bd : n^N * count bad ≤ Fintype.card (Fin N → Fin m → K) :=
      boost_pair h hn wide sub rows field
    have est (u : rest e → Fin m → F) : n^N * count bad ≤ Fintype.card (Fin N → Fin m → K) := bd
    let flip := (makeK (ι:=Fin m) B e).trans (Equiv.prodComm _ _)
    apply change_count flip (fun z => bad z.2) _
      (product_est (fun _ => bad) _ est)
    intro A fail
    exact no_pair_embedding (τ:=τ) B fail.2 e (fun i => (u i).property)
  simp [size,count_sum]

def LargePair (b N : ℕ) (A : Fin m → Fin n → F) :=
  ∃ S : Finset (Fin n), N*b ≤ S.card ∧ PairOn A S

theorem uniform_pair (B : Module.Basis (Fin b) F K)
    {v : τ → Fin m → K} (h : GoodPairs v) (hn : 3 ≤ n)
    (wide : 4*Fintype.card τ ≤ N) (sub : N ≤ n)
    (rows : m ≤ n^3) (field : n^10 ≤ Fintype.card K)
    (absorb : 2^n * n^a ≤ n^N) :
    n^a * count (LargePair (F:=F) (m:=m) (n:=n) b N) ≤
      Fintype.card (Fin m → Fin n → F) := by
  have est := union_est (LargePair (F:=F) (m:=m) (n:=n) b N)
    (fun (S : Finset (Fin n)) A => N*b ≤ S.card ∧ PairOn A S) _ _ (fun _ hx => hx)
    (pair_bound B h hn wide sub rows field)
  rw [Fintype.card_finset,Fintype.card_fin] at est
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n by positivity)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ absorb).trans est

open Filter

theorem pair_finite {q n b l N m a : ℕ} [Fact (Nat.Prime q)]
    (hq : 25 ≤ q) (hb : 0 < b) (field : n^10 ≤ q^b) (hn : 3 ≤ n)
    (hl : 0 < l) (samples : m ≤ l^3) (rows : m ≤ n^3)
    (room : 2100*b*l ≤ N) (sub : N ≤ n) (absorb : 2^n*n^a ≤ n^N) :
    n^a * count (LargePair (F:=ZMod q) (m:=m) (n:=n) b N) ≤
      Fintype.card (Fin m → Fin n → ZMod q) := by
  let K := GaloisField q b
  let : Fintype K := Fintype.ofFinite K
  let B : Module.Basis (Fin b) (ZMod q) K :=
    Module.finBasisOfFinrankEq _ _ (GaloisField.finrank q hb.ne')
  have four : (4:K) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff K q 4).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  have prime := Fact.out (p:=Nat.Prime q)
  obtain ⟨t,ht⟩ : ∃ t, q = 2*t+3 := by
    obtain ⟨u,hu⟩ := prime.odd_of_ne_two (by omega)
    exact ⟨u-1,by omega⟩
  have lb := rows.trans ((Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 10)).trans field)
  obtain ⟨A,good⟩ := dense_exact q m l b 5 t 2 ht (by omega) hb.ne' lb samples
  have two : (2 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 2).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  have ten : (10 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 10).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  let : NeZero l := ⟨hl.ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  let v := fun i h => repeatCols 7 (fun h i => algebraMap (ZMod q) K (A h i)) h i
  have ok : GoodPairs v := seven_witness good (by omega) two ten four B
  apply uniform_pair B ok hn _ sub rows _ absorb
  · rw [Fintype.card_prod,Fintype.card_fin,dense_variables]
    exact le_trans (le_of_eq (by ring)) room
  rw [field_card B,ZMod.card]
  exact field

theorem pair_law {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) (k a : ℕ) :
    ∃ b C : ℕ, 0 < b ∧ C = shrink (padCost k (k+1))*b ∧
    ∀ᶠ n in atTop, n^a * count (LargePair (F:=ZMod (q n)) (m:=m n) (n:=n) b (n/C)) ≤
      Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,h⟩ := exists_nat_gt (8/κ)
  have Hpos : 0 < H := by exact_mod_cast (lt_trans (by positivity : 0 < 8/κ) h)
  let b := H*3
  let C := shrink (padCost k (k+1))*b
  let D := 2100*b*C
  have bp : 0 < b := by unfold b; positivity
  have cp : 0 < C := by unfold C shrink; positivity
  have dp : 0 < D := by unfold D; positivity
  refine ⟨b,C,bp,rfl,?_⟩
  filter_upwards [modulus_sizes hκ h law,sample_sizes samples,sample_room samples dp,
    eventually_ge_atTop 3,eventually_ge_atTop D,eventually_ge_atTop (2^(4*C)),
    eventually_ge_atTop (2*C*(a+1))] with n big row fit hn hd he hf
  have field : n^10 ≤ q n ^ b := by
    rw [show b = H*3 by rfl,pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 10 ≤ 4*3)).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_left big.2 _)
  have sm : 2100*b*(n/D) ≤ n/C := (Nat.le_div_iff_mul_le cp).mpr (by
    rw [show 2100*b*(n/D)*C=D*(n/D) by unfold D; ring]
    exact Nat.mul_div_le _ _)
  exact pair_finite big.1 bp field hn (Nat.div_pos hd dp) fit (by omega) sm
    (Nat.div_le_self _ _) (absorb_subsets cp he hf)

end
end TernaryLWE.Extension.First
