import Complete

/-! Plain cancellation on a complete large set is the remaining
second-order event after increasing the test order by one. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

open Filter

variable {n m q k : ℕ} [Fact (Nat.Prime q)]

def CompletePair (k : ℕ) (A : Fin m → Fin n → ZMod q) :=
  ∃ (T S : Finset (Fin n)) (b : Fin m → ZMod q) (x : Fin n → ZMod q)
    (c : Table (Fin n) (Fin m) (ZMod q)), T.card = 2 ∧ Disjoint T S ∧
    n ≤ shrink (padCost k (k+1))*S.card ∧ (∀ i, x i ≠ 0) ∧ c T ≠ 0 ∧
    (∀ V, c V ≠ 0 → V.card = 2) ∧
    ∀ U ⊆ T ∪ S, U.card = 5 → alt U (render A b x c) = 0

def ThirdUp (k : ℕ) (A : Fin m → Fin n → ZMod q) :=
  ∃ H : Family (Fin n), H.card ≤ n^k ∧ (∀ U ∈ H, U.card = (k+1)+3) ∧
    ∃ b x, (∀ i, x i ≠ 0) ∧ ∃ j, 3 ≤ j ∧ j ≤ k+1 ∧
      RankDefect (survives H ((k+1)+3) (radius n (k+1))) A b x j

lemma split_residual {A : Fin m → Fin n → ZMod q} (hk : 0 < k) (hn : 32 ≤ n)
    (pos : 0 < radius n (k+1)) (lg : n^(k+1) < radius n (k+1)^((k+1)+1))
    (lt : k+1 < n/4) (bad : Residual k A) : CompletePair k A ∨ ThirdUp k A := by
  obtain ⟨H,hm,all,b,x,hx,j,lo,hi,c,h,_⟩ := bad
  have th := thick_survives all pos (by
    rw [show (k+1)+3-2=k+1+1 by omega]
    exact (hm.trans (Nat.pow_le_pow_right (by omega : 0 < n) (Nat.le_succ k))).trans_lt lg)
  by_cases eq : j = 2
  · subst j
    obtain ⟨T,nt⟩ := h.exists_nonzero
    obtain ⟨live,len⟩ := h.layer T nt
    obtain ⟨S,dis,sz,complete⟩ := complete_through hk (by omega) hm all pos th hn lt live len
    exact Or.inl ⟨T,S,b,x,c,len,dis,sz,hx,nt,fun V nv => (h.layer V nv).2,
      fun U inc card => h.cancel U (complete U inc (by omega)) card⟩
  exact Or.inr ⟨H,hm,all,b,x,hx,j,by omega,hi,(defect_iff th).mpr ⟨c,h⟩⟩

theorem gap_split {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (ProductProof (m:=gapSamples n) (n:=n) (q:=q n) k) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) +
        n^a * (count (CompletePair (m:=gapSamples n) (n:=n) (q:=q n) k) +
          count (ThirdUp (m:=gapSamples n) (n:=n) (q:=q n) k)) := by
  filter_upwards [gap_residual hκ q law hk a,room_law (k+1),eventually_ge_atTop 32]
    with n est room hn
  obtain ⟨pos,lg,lt,_⟩ := room
  apply est.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simp only [count_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  by_cases h : Residual k A
  · rcases split_residual hk hn pos lg lt h with ok|ok <;> simp [ok] <;> split_ifs <;> omega
  simp [h]

end
end TernaryLWE.Extension.First
