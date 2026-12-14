import WideScript

/-! The mask count is uniform over all alphabets containing the
ternary set. The random matrix is drawn only once. -/
namespace TernaryLWE.Extension.Wide
open MvPolynomial SemaevLastFall TernaryLWEProofSize
open scoped Classical
noncomputable section

variable {F σ τ ι : Type} [Field F] [Fintype σ] [Fintype τ]


variable [Fintype F] [DecidableEq F] [DecidableEq σ]

def ShortWide (s : ℕ) (A : ι → σ → F) : Prop :=
  ∃ (b : ι → F) (E : ι → Finset F) (S : σ → Finset F),
    (∀ i, ternary F ⊆ E i) ∧ (∀ j, ternary F ⊆ S j) ∧
    ∃ (rows : List (MvPolynomial σ F)) (p : MvPolynomial σ F),
      Script (system A b E S) rows ∧ p ∈ rows ∧ p ≠ 0 ∧ p.totalDegree ≤ 2 ∧
      (large s rows).card < 2^(s-3)

structure Guarantees (A : ι → σ → F) (D : ℕ) : Prop where
  degree : ∀ b E S, (∀ i, ternary F ⊆ E i) → (∀ j, ternary F ⊆ S j) →
    ∀ p ∈ cappedSpace (system A b E S) D, p.totalDegree ≤ 2 → p = 0
  expanded : ∀ b E S, (∀ i, ternary F ⊆ E i) → (∀ j, ternary F ⊆ S j) →
    ∀ rows p, Script (system A b E S) rows → p ∈ rows → p ≠ 0 → p.totalDegree ≤ 2 →
    2^((D+1)/2-3) ≤ (large ((D+1)/2) rows).card ∧ 2^((D+1)/2-3) ≤ size rows

theorem of_good {D : ℕ} {A : ι → σ → F} (hF : (ternary F).card = 3)
    (hard : Hard (augmented A) D) (long : ¬ShortWide ((D+1)/2) A) :
    Guarantees A D := by
  constructor
  · intro b E S he hs p hp low
    exact hard _ _ (simulate hF he hs D hp) low
  intro b E S he hs rows p valid mem nz low
  have lg : 2^((D+1)/2-3) ≤ (large ((D+1)/2) rows).card :=
    le_of_not_gt fun lt => long ⟨b,E,S,he,hs,rows,p,valid,mem,nz,low,lt⟩
  exact ⟨lg,lg.trans (large_le_size _ _)⟩

variable [CharP F (Fintype.card F)]

theorem wide_masks (hF : (ternary F).card = 3) (hn : 64 ≤ Fintype.card σ)
    (D s : ℕ) (hs : 3 ≤ s) (hmax : s ≤ Fintype.card σ) (bound : 2*s ≤ D+1)
    (A : ι → σ → F) (short : ShortWide s A) :
    Fintype.card (σ → Bool) ≤ 16 * count (Fails D A) := by
  obtain ⟨b,E,S,he,hscr,rows,p,proof,hp,nz,low,small⟩ := short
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
  have paid := script_replay hF (emb mask) (by omega : 3 ≤ D) (by omega) bound he hscr proof hp (by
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

variable [Fintype ι] [DecidableEq ι]

theorem wide_count (hF : (ternary F).card = 3) (hn : 64 ≤ Fintype.card σ)
    (D t u v : ℕ) (hq : Fintype.card F = 2*t+3)
    (hd : 5 ≤ D) (fits : (D+1)/2 ≤ Fintype.card σ)
    (rank : ∀ (τ : Type) [Fintype τ] [DecidableEq τ],
      Fintype.card σ / 4 ≤ Fintype.card τ → Fintype.card τ ≤ Fintype.card σ →
      v * count (fun A : τ ⊕ ι → τ → F => ¬ExactThrough A t D) ≤
        u * Fintype.card (τ ⊕ ι → τ → F)) :
    v * count (fun A : ι → σ → F => ¬Guarantees A D) ≤
      34 * u * Fintype.card (ι → σ → F) := by
  have cert (τ : Type) [Fintype τ] [DecidableEq τ] (lo : Fintype.card σ / 4 ≤ Fintype.card τ)
      (hi : Fintype.card τ ≤ Fintype.card σ) :
      v * count (augEasy (F:=F) (τ:=τ) (ι:=ι) D) ≤ 2*u*Fintype.card (ι → τ → F) := by
    apply augmented_transfer hF _ _ _ (by omega)
    apply le_trans _ (rank τ lo hi)
    apply Nat.mul_le_mul_left
    rw [count_eq, count_eq]
    exact Nat.card_le_card_of_injective (fun a =>
      ⟨a.val,fun good => a.property (degree_exclusion a.val hq (by omega) good)⟩)
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  have short : v * count (ShortWide (F:=F) (σ:=σ) (ι:=ι) ((D+1)/2)) ≤
      16*(2*u)*Fintype.card (ι → σ → F) := by
    apply average _ (Fails D) _ _ _ (wide_masks hF hn D _ (by omega) fits (by omega))
    intro mask
    by_cases enough : Fintype.card σ / 4 ≤ Fintype.card (Live mask)
    · exact projected_transfer mask D _ _ (cert _ enough (Fintype.card_le_of_injective _ (emb mask).injective))
    simp [count,Fails,enough]
  have sub : count (fun A : ι → σ → F => ¬Guarantees A D) ≤
      count (augEasy (F:=F) (τ:=σ) (ι:=ι) D) +
      count (ShortWide (F:=F) (σ:=σ) (ι:=ι) ((D+1)/2)) := by
    simp only [count_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases h : augEasy D A
    · simp [h]; split_ifs <;> omega
    by_cases z : ShortWide ((D+1)/2) A
    · simp [z]; split_ifs <;> omega
    have ok := of_good hF (not_not.mp h) z
    simp [ok]
  apply (Nat.mul_le_mul_left _ sub).trans
  rw [mul_add]
  exact (Nat.add_le_add (cert σ (Nat.div_le_self _ 4) le_rfl) short).trans (by ring_nf; exact le_rfl)

end
end TernaryLWE.Extension.Wide
