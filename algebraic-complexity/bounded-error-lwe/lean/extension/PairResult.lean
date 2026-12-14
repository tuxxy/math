import QuintCancel

/-! Rarity of every order-two defect with budget n^k and marks of
size k+4, and the resulting reduction to orders three through k+1. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

open Filter

variable {n m q k : ℕ} [Fact (Nat.Prime q)]

lemma complete_to_pair (hq : 25 ≤ q) {A : Fin m → Fin n → ZMod q}
    (bad : CompletePair k A) (b : ℕ) :
    LargePair b (n/(shrink (padCost k (k+1))*b)) A := by
  obtain ⟨T,S,y,x,c,len,dis,sz,hx,nt,layer,kill⟩ := bad
  obtain ⟨a,d,ne,rfl⟩ := Finset.card_eq_two.mp len
  have six : (6 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 6).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  refine ⟨S,?_,a,d,Finset.disjoint_left.mp dis (by simp),Finset.disjoint_left.mp dis (by simp),
    ne,scaledPair x c,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < shrink (padCost k (k+1)) by
      unfold shrink; positivity)
    rw [← mul_assoc,mul_right_comm]
    exact (Nat.mul_div_le _ _).trans sz
  · intro i j
    unfold scaledPair
    rw [Finset.pair_comm,mul_comm]
  · exact smul_ne_zero (inv_ne_zero (mul_ne_zero (hx _) (hx _))) nt
  intro u hu i hi j hj l hl r hr sep
  apply quint_cancel (b:=y) six hx layer sep
  apply kill
  · simp only [Finset.insert_union,Finset.singleton_union,Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    exact ⟨hu,hi,hj,hl,hr⟩
  obtain ⟨ui,uj,ul,ur,ij,il,ir,jl,jr,lr⟩ := sep
  simp [ui,uj,ul,ur,ij,il,ir,jl,jr,lr]

theorem complete_rare {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) (k a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (CompletePair (m:=m n) (n:=n) (q:=q n) k) ≤
        Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  obtain ⟨b,C,_,rfl,est⟩ := pair_law hκ q m law samples k a
  filter_upwards [est,modulus_sizes hκ hH law] with n ok field
  exact (Nat.mul_le_mul_left _ (count_le (fun _ bad => complete_to_pair field.1 bad b))).trans ok

def PaddedPair (k : ℕ) (A : Fin m → Fin n → ZMod q) : Prop :=
  ∃ (H : Family (Fin n)), H.card ≤ n^k ∧ (∀ U ∈ H, U.card = (k+1)+3) ∧
    ∃ (b : Fin m → ZMod q) (x : Fin n → ZMod q), (∀ i, x i ≠ 0) ∧
      RankDefect (survives H ((k+1)+3) (radius n (k+1))) A b x 2

theorem padded_rare {κ : ℝ} (hκ : 0 < κ)
    (q m : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (law : ModulusLaw κ q) (samples : SampleLaw m) {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (PaddedPair (m:=m n) (n:=n) (q:=q n) k) ≤
        Fintype.card (Fin (m n) → Fin n → ZMod (q n)) := by
  filter_upwards [complete_rare hκ q m law samples k a,room_law (k+1),
    eventually_ge_atTop 32] with n est room hn
  obtain ⟨pos,lg,lt,_⟩ := room
  apply le_trans _ est
  apply Nat.mul_le_mul_left
  apply count_le
  rintro A ⟨H,hm,all,b,x,hx,bad⟩
  have th := thick_survives all pos (by
    rw [show (k+1)+3-2=k+1+1 by omega]
    exact (hm.trans (Nat.pow_le_pow_right (by omega : 0 < n) (Nat.le_succ k))).trans_lt lg)
  obtain ⟨c,h⟩ := (defect_iff th).mp bad
  obtain ⟨T,nt⟩ := h.exists_nonzero
  obtain ⟨live,len⟩ := h.layer T nt
  obtain ⟨S,dis,sz,complete⟩ := complete_through hk (by omega) hm all pos th hn lt live len
  exact ⟨T,S,b,x,c,len,dis,sz,hx,nt,fun V nv => (h.layer V nv).2,
    fun U inc card => h.cancel U (complete U inc (by omega)) card⟩

theorem gap_pair_rare {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (PaddedPair (m:=gapSamples n) (n:=n) (q:=q n) k) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) :=
  padded_rare hκ q gapSamples law gap_law hk a

theorem gap_third {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (ProductProof (n:=n) (q:=q n) (m:=gapSamples n) k) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) +
        n^a * count (ThirdUp (n:=n) (q:=q n) (m:=gapSamples n) k) := by
  filter_upwards [gap_split hκ q law hk (a+1),complete_rare hκ q gapSamples law gap_law k (a+1),
    eventually_ge_atTop 2] with n est pair hn
  rw [mul_add,← add_assoc] at est
  have big := est.trans (Nat.add_le_add_right (Nat.add_le_add_left pair _) _)
  rw [← two_mul,pow_succ,mul_comm (n^a),mul_assoc,mul_assoc] at big
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  rw [mul_add n]
  exact big.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)

end
end TernaryLWE.Extension.First
