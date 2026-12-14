import PairLaw

/-! A one-order increase in the test leaves the mark budget unchanged.
Any short proof then forces either a dense order-two defect or a
defect at order at least three, apart from a negligible set of matrices. -/
namespace TernaryLWE.Extension.First
open MvPolynomial
open scoped Classical
noncomputable section

variable {F K σ τ ι : Type} [Field F] [Field K] [Fintype ι]

open Filter

variable {n m q k : ℕ} [Fact (Nat.Prime q)]

def ProductProof (k : ℕ) (A : Fin m → Fin n → ZMod q) :=
  ∃ b rows v, Paid (system A b) rows v ∧ v ≤ n^k ∧ ∃ p ∈ rows, p ≠ 0 ∧ p.totalDegree ≤ 2

def Residual (k : ℕ) (A : Fin m → Fin n → ZMod q) :=
  ∃ H : Family (Fin n), H.card ≤ n^k ∧ (∀ U ∈ H, U.card = (k+1)+3) ∧
    ∃ y x, (∀ i, x i ≠ 0) ∧ ∃ j, 2 ≤ j ∧ j ≤ k+1 ∧
      ∃ c, Fall (survives H ((k+1)+3) (radius n (k+1))) A y x j c ∧
        (j = 2 → n^2 < 100000000*(edges c).card)

lemma residual_of_short {A : Fin m → Fin n → ZMod q} (hn : 1 ≤ n) (hq : 25 ≤ q)
    (pos : 0 < radius n (k+1)) (lg : n^(k+1) < radius n (k+1) ^ ((k+1)+1))
    (lt : k+1 < n/4) (room : 3*margin n (k+1)*n^2 < ((n/4)^3+1023)/1024)
    (good : TensorGood A) (first : ¬AtOrder (k+1) 1 A) (pair : ¬SparsePair k A)
    (proof : ProductProof k A) : Residual k A := by
  obtain ⟨y,rows,v,valid,cheap,p,mem,ne,le⟩ := proof
  have up : n^k ≤ n^(k+1) := Nat.pow_le_pow_right hn (Nat.le_succ k)
  obtain ⟨H,bd,all,th,x,hx,j,hj,c,h⟩ :=
    short_fall (three_errors (by omega)) valid mem ne le pos (d:=k+1) ((cheap.trans up).trans_lt lg)
  have six : (6 : ZMod q) ≠ 0 := by
    have z := (CharP.cast_eq_zero_iff (ZMod q) q 6).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega) (by omega))
    simpa using z
  have sp := h.spread six hx th good (by rw [Fintype.card_fin]; exact room) (by omega)
  have jpos := h.positive sp (by omega)
  have lo : 2 ≤ j := by
    by_contra! less
    have ej : j = 1 := by omega
    subst j
    exact first ⟨H,(bd.trans cheap).trans up,all,y,x,hx,(defect_iff th).mpr ⟨c,h⟩⟩
  refine ⟨H,bd.trans cheap,all,y,x,hx,j,lo,hj,c,h,?_⟩
  intro ej
  subst j
  exact lt_of_not_ge (fun sparse => pair ⟨H,bd.trans cheap,all,y,x,c,hx,h,sparse⟩)

theorem gap_residual {κ : ℝ} (hκ : 0 < κ) (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (law : ModulusLaw κ q) {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∀ᶠ n in atTop,
      n^a * count (ProductProof (m:=gapSamples n) (n:=n) (q:=q n) k) ≤
        Fintype.card (Fin (gapSamples n) → Fin n → ZMod (q n)) +
        n^a * count (Residual (m:=gapSamples n) (n:=n) (q:=q n) k) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (8/κ)
  filter_upwards [tensor_law hκ q gapSamples law gap_law (a+1),
    gap_first_rare hκ q law (Nat.succ_pos k) (a+1),gap_sparse_rare hκ q law hk (a+1),
    room_law (k+1),modulus_sizes hκ hH law,eventually_ge_atTop 3] with n tensor first pair room field hn
  obtain ⟨rp,lg,lt,rd⟩ := room
  have split : count (ProductProof (m:=gapSamples n) (n:=n) (q:=q n) k) ≤
      count (fun A : Fin (gapSamples n) → Fin n → ZMod (q n) => ¬TensorGood A) +
      count (AtOrder (m:=gapSamples n) (n:=n) (q:=q n) (k+1) 1) +
      count (SparsePair (m:=gapSamples n) (n:=n) (q:=q n) k) +
      count (Residual (m:=gapSamples n) (n:=n) (q:=q n) k) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases ok : TensorGood A
    · by_cases bad : AtOrder (k+1) 1 A
      · simp [bad]; split_ifs <;> omega
      by_cases fail : SparsePair k A
      · simp [fail]; split_ifs <;> omega
      by_cases existsProof : ProductProof k A
      · have result := residual_of_short (by omega) field.1 rp lg lt rd ok bad fail existsProof
        simp [existsProof,result]
      simp [existsProof]
    simp [ok]; split_ifs <;> omega
  have z := Nat.mul_le_mul_left (n^(a+1)) split
  rw [mul_add,mul_add,mul_add] at z
  have big := z.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add tensor first) pair) _)
  rw [pow_succ,mul_comm (n^a),mul_assoc,mul_assoc] at big
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  rw [mul_add n]
  exact big.trans (Nat.add_le_add_right
    ((show ∀ x : ℕ, x+x+x = 3*x by intro x; ring) _ |>.le.trans (Nat.mul_le_mul_right _ hn)) _)

end
end TernaryLWE.Extension.First
