import TernaryLWERestriction

/-! Exact counting on the Boolean cube, with all offsets quantified
inside the bad event. A proof may depend on the sampled matrix. -/
namespace TernaryLWE
open MvPolynomial SemaevLastFall TernaryLWEProofSize
noncomputable section
open scoped Classical

variable {α β F σ ι : Type}

def count [Fintype α] (P : α → Prop) : ℕ := (Finset.univ.filter P).card

theorem count_eq [Fintype α] (P : α → Prop) :
    count P = Nat.card {x // P x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem count_sum [Fintype α] (P : α → Prop) :
    count P = ∑ x, if P x then 1 else 0 := Finset.card_filter .. 

theorem count_swap [Fintype α] [Fintype β] (P : α → β → Prop) :
    ∑ a, count (P a) = ∑ b, count (fun a => P a b) := by
  simp only [count_sum]
  exact Finset.sum_comm

/-- Finite averaging with integer denominators. -/
theorem average [Fintype α] [Fintype β] [Nonempty β]
    (P : α → Prop) (Q : α → β → Prop) (k u v : ℕ)
    (many : ∀ a, P a → Fintype.card β ≤ k * count (Q a))
    (few : ∀ b, v * count (fun a => Q a b) ≤ u * Fintype.card α) :
    v * count P ≤ k * u * Fintype.card α := by
  have lower : count P * Fintype.card β ≤ k * ∑ a, count (Q a) := by
    rw [count_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    split_ifs with h
    · simpa only [one_mul] using many a h
    · simp
  rw [count_swap] at lower
  have upper : v * ∑ b, count (fun a => Q a b) ≤ Fintype.card β * (u * Fintype.card α) := by
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun b _ => few b)
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α := β))
  calc
    _ = v * (count P * Fintype.card β) := by ring
    _ ≤ v * (k * ∑ b, count (fun a => Q a b)) := Nat.mul_le_mul_left v lower
    _ = k * (v * ∑ b, count (fun a => Q a b)) := by ring
    _ ≤ k * (Fintype.card β * (u * Fintype.card α)) := Nat.mul_le_mul_left k upper
    _ = _ := by ring

abbrev Live (mask : σ → Bool) := {i // mask i = true}

def emb (mask : σ → Bool) : Live mask ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩

variable [Fintype σ] [DecidableEq σ]

private theorem weighted_masks :
    ∑ mask : σ → Bool, 2 ^ (Fintype.card σ - Fintype.card (Live mask)) =
      (3 : ℕ) ^ Fintype.card σ := by
  have w (mask : σ → Bool) :
      ∏ i, (if mask i = true then (1:ℕ) else 2) =
        2 ^ (Fintype.card σ - Fintype.card (Live mask)) := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
    rw [← Fintype.card_subtype, Fintype.card_subtype_compl]
  rw [← Finset.sum_congr rfl (fun mask _ => w mask)]
  simpa only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Finset.prod_const,
    Finset.card_univ] using
    (Fintype.prod_sum (κ := fun _ : σ => Bool)
      (fun _ b => if b = true then (1:ℕ) else 2)).symm

private theorem powers (n : ℕ) (hn : 64 ≤ n) :
    16 * 3 ^ n ≤ 2 ^ n * 2 ^ (n - n / 4) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 68
    · interval_cases n <;> decide
    have H := ih (n-4) (by omega) (by omega)
    rw [show n - n/4 = ((n-4) - (n-4)/4) + 3 by omega]
    conv_lhs => arg 2; rw [show n = n-4+4 by omega, pow_add]
    conv_rhs => arg 1; rw [show n = n-4+4 by omega, pow_add]
    rw [pow_add]
    calc
      _ = 16 * 3^(n-4) * 81 := by ring
      _ ≤ 2^(n-4) * 2^(n-4-(n-4)/4) * (16 * 8) :=
        Nat.mul_le_mul H (by decide)
      _ = _ := by ring

/-- Size tails are charged to the surviving masks before averaging across
matrices. No asymptotic concentration assumption is needed. -/
theorem small_masks (hn : 64 ≤ Fintype.card σ) :
    16 * count (fun mask : σ → Bool => Fintype.card (Live mask) < Fintype.card σ / 4) ≤
      2 ^ Fintype.card σ := by
  let n := Fintype.card σ
  let bad := fun mask : σ → Bool => Fintype.card (Live mask) < n / 4
  have tail : count bad * 2 ^ (n - n / 4) ≤ 3 ^ n := by
    rw [count_sum, Finset.sum_mul, ← weighted_masks (σ := σ)]
    apply Finset.sum_le_sum
    intro mask _
    split_ifs with h
    · rw [one_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (le_of_lt h) n)
    · simp
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℕ) ^ (n - n/4) by positivity)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ tail).trans (powers n hn)

variable [Field F] [Fintype F] [DecidableEq F]

def Short (s : ℕ) (A : ι → σ → F) : Prop :=
  ∃ (b : ι → F) (rows : List (MvPolynomial σ F)) (p : MvPolynomial σ F),
    Proof (system A b) rows p ∧ p ≠ 0 ∧ p.totalDegree ≤ 2 ∧
      (large s rows).card < 2 ^ (s-3)

def Fails (D : ℕ) (A : ι → σ → F) (mask : σ → Bool) : Prop :=
  Fintype.card σ / 4 ≤ Fintype.card (Live mask) ∧
    ¬Hard (augmented (project (emb mask) A)) D

theorem many_masks (hF : (ternary F).card = 3) (hn : 64 ≤ Fintype.card σ)
    (D s : ℕ) (hs : 3 ≤ s) (hmax : s ≤ Fintype.card σ) (bound : 2*s ≤ D+1)
    (A : ι → σ → F) (short : Short s A) :
    Fintype.card (σ → Bool) ≤ 16 * count (Fails D A) := by
  obtain ⟨b, rows, p, proof, nz, low, small⟩ := short
  obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp nz)
  have hc := (support_card p ha).trans low
  let n := Fintype.card σ
  let bad := fun mask : σ → Bool => Fintype.card (Live mask) < n/4
  let unusable := (Finset.univ.filter bad) ∪ (Finset.univ.filter (Fails D A))
  have card : unusable.card ≤ count bad + count (Fails D A) :=
    by
      have hh : (Finset.univ.filter bad).card = count bad := by
        rw [count_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [← hh]
      exact Finset.card_union_le _ _
  have loss : (large s rows).card * 2 ^ (n-s) ≤ 2 ^ (n-3) := by
    apply (Nat.mul_le_mul_right (2^(n-s)) small.le).trans
    rw [← pow_add, show s-3+(n-s) = n-3 by unfold n; omega]
  have target : 2^(n-2) ≤ 2^(n-a.support.card) :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hc n)
  rw [Fintype.card_fun, Fintype.card_bool]
  by_contra! h
  have tail : 16 * count bad ≤ 2^n := small_masks hn
  have h2 : 2 ^ n = 4 * 2 ^ (n-2) := by
    conv_lhs => rw [show n = 2+(n-2) by unfold n; omega, pow_add]
    rfl
  have h3 : 2 ^ n = 8 * 2 ^ (n-3) := by
    conv_lhs => rw [show n = 3+(n-3) by unfold n; omega, pow_add]
    rfl
  change 16 * count (Fails D A) < 2 ^ n at h
  obtain ⟨mask, hu, keep, drop⟩ := exists_mask_retaining_target a.support (large s rows)
    unusable s (fun t ht => (Finset.mem_filter.mp ht).2)
    (show unusable.card + (large s rows).card * 2^(n-s) < 2^(n-a.support.card) by omega)
  have good : Hard (augmented (project (emb mask) A)) D := by
    by_contra no
    apply hu
    by_cases tiny : bad mask
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,tiny⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt tiny,no⟩)
  have paid := replay hF (emb mask) A b D s (by omega) bound rows p proof (by
    intro t ht sub
    apply drop t ht
    intro i hi
    obtain ⟨j,rfl⟩ := sub hi
    exact j.property)
  have low' := (kill_degree (emb mask) p).trans low
  rw [normal_small hF _ low'] at paid
  have z := good _ _ paid low'
  have sub : ↑a.support ⊆ Set.range (emb mask) := fun i hi => ⟨⟨i, keep i hi⟩, rfl⟩
  apply mem_support_iff.mp ha
  have v := congrArg (fun v : MvPolynomial (Live mask) F => v.coeff (a.comapDomain (emb mask) (emb mask).injective.injOn)) z
  rw [coeff_killCompl, Finsupp.mapDomain_comapDomain _ (emb mask).injective _ sub] at v
  exact v

end
end TernaryLWE
