import TernaryLWESyzygy
import TernaryLWESizeTransfer

/-! Literal degree bounds from the graded test. No exclusion, closure,
division, or affine lifting assumption is used here. -/
namespace TernaryLWE
open MvPolynomial SemaevLastFall TernaryLWEFilteredClosure
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype F] [Fintype σ] [Fintype ι] [DecidableEq ι]

theorem cap_in_window (A : ι → σ → F) (b : ι → F) {D t : ℕ}
    (hq : Fintype.card F = 2*t+3) (hD : 3 ≤ D) (hex : ExactThrough A t D)
    {p : MvPolynomial σ F} (hp : p ∈ cappedSpace (system A b) D) :
    values p ∈ window (low A b) (D-2) := by
  have incl : cappedSpace (system A b) D ≤
      (window (low A b) (D-2)).comap values.toLinearMap := by
    apply cappedSpace_le
    · intro u hu _
      change values u ∈ window _ _
      rcases hu with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · have ho : (1 : Fn σ F) ∈ below (D-2) := by
          rw [← map_one (values (F := F) (σ := σ))]
          apply below_values
          simp
          omega
        simpa only [one_mul, low, cubic] using one_term (low A b) (D-2) i ho
      · have z : values (gridEquation (Finset.univ : Finset F) i) = 0 := by
          ext x
          rw [values_at]
          exact eval_gridEquation_eq_zero _ _ _ (Finset.mem_univ _)
        rw [z]
        exact Submodule.zero_mem _
    · intro u g hg fits
      change values g ∈ window (low A b) (D-2) at hg
      change values (u*g) ∈ window _ _
      by_cases hu : u = 0
      · simp [hu]
      by_cases hz : g = 0
      · simp [hz]
      rw [totalDegree_mul_of_isDomain hu hz] at fits
      obtain ⟨a,ha,eq⟩ := (mem_window _ _ _).mp
        (descend A b hq hex (k := D-2) (d := g.totalDegree) (by omega) hg
          (below_values (by omega)))
      rw [map_mul, ← eq, act_apply, Finset.mul_sum]
      apply Submodule.sum_mem
      intro i _
      rw [← mul_assoc]
      apply one_term
      by_cases small : g.totalDegree ≤ 2
      · have z : a i = 0 := by
          simpa [below, show g.totalDegree - 2 = 0 by omega] using ha i
        simp [z]
      exact below_mul (below_values (p := u) (k := u.totalDegree+1) (by omega))
        (ha i) (by omega)
  exact incl hp

theorem at_own_degree (A : ι → σ → F) (b : ι → F) {D t d : ℕ}
    (hq : Fintype.card F = 2*t+3) (hD : 3 ≤ D) (hex : ExactThrough A t D) (hd : d ≤ D)
    {p : MvPolynomial σ F} (hp : p ∈ cappedSpace (system A b) d) :
    values p ∈ window (low A b) (p.totalDegree-2) :=
  descend A b hq hex (by omega : D-2+2 ≤ D)
    (cap_in_window A b hq hD hex (cappedSpace_mono _ hd hp))
    (below_values (by omega))

theorem degree_exclusion (A : ι → σ → F) {D t : ℕ}
    (hq : Fintype.card F = 2*t+3) (hD : 3 ≤ D) (hex : ExactThrough A t D) :
    Hard (system A) D := by
  intro b p hp short
  obtain ⟨a,ha,he⟩ := (mem_window _ _ _).mp (at_own_degree A b hq hD hex le_rfl hp)
  have z : a = 0 := funext fun i => by
    simpa [below, show p.totalDegree-2 = 0 by omega] using ha i
  rw [z, map_zero] at he
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ : σ => (Finset.univ : Finset F))
  · intro j
    rw [Finset.card_univ]
    exact (degreeOf_le_totalDegree p j).trans_lt (by omega)
  · intro x _
    rw [← values_at, ← he]
    rfl

omit [Fintype ι] [DecidableEq ι] in
theorem grid_direct (A : ι → σ → F) (b : ι → F) {d : ℕ} (p : MvPolynomial σ F)
    (deg : p.totalDegree ≤ d) (vanish : values p = 0) :
    p ∈ directSpan (system A b) d := by
  have zero (x : σ → F) (_ : ∀ i, x i ∈ (Finset.univ : Finset F)) : eval x p = 0 := by
    rw [← values_at, vanish]; rfl
  obtain ⟨c, budget, eq⟩ := combinatorial_nullstellensatz_exists_linearCombination
    (fun _ : σ => (Finset.univ : Finset F)) (fun _ => Finset.univ_nonempty) p zero
  rw [eq, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.subset_span
  exact ⟨c i, gridEquation Finset.univ i, Or.inr ⟨i,rfl⟩, rfl,
    by simpa only [smul_eq_mul, gridEquation, mul_comm] using (budget i).trans deg⟩

theorem capped_eq_direct (A : ι → σ → F) (b : ι → F) {D t d : ℕ}
    (hq : Fintype.card F = 2*t+3) (hD : 3 ≤ D) (hex : ExactThrough A t D) (hd : d ≤ D) :
    cappedSpace (system A b) d = directSpan (system A b) d := by
  apply le_antisymm _ (directSpan_le_cappedSpace _ _)
  intro p hp
  have pd := totalDegree_le_of_mem_cappedSpace hp
  obtain ⟨a,ha,he⟩ := (mem_window _ _ _).mp (at_own_degree A b hq hD hex hd hp)
  have lift (i : ι) : ∃ v : MvPolynomial σ F,
      v ∈ directSpan (system A b) d ∧ values v = a i * low A b i := by
    rcases mem_below.mp (ha i) with h | ⟨u,hu,hu'⟩
    · exact ⟨0, Submodule.zero_mem _, by simp [h]⟩
    refine ⟨u * sample (A i) (b i), ?_, by rw [map_mul, hu']; rfl⟩
    apply Submodule.subset_span
    exact ⟨u, sample (A i) (b i), Or.inl ⟨i,rfl⟩, rfl,
      (totalDegree_mul _ _).trans (by have := sample_degree (A i) (b i); omega)⟩
  choose v hv eq using lift
  have sum : ∑ i, v i ∈ directSpan (system A b) d := Submodule.sum_mem _ (fun i _ => hv i)
  have sd := totalDegree_le_of_mem_cappedSpace (directSpan_le_cappedSpace _ _ sum)
  have diff := grid_direct A b (p - ∑ i, v i) ((totalDegree_sub _ _).trans (max_le pd sd))
    (by simp only [map_sub, map_sum, eq, ← act_apply, he, sub_self])
  simpa only [sub_add_cancel] using Submodule.add_mem _ diff sum

variable [DecidableEq F] [DecidableEq σ]

/-- A single estimate for leading-form exactness also suffices for size.
The bad event does not quantify over right-hand sides or proofs. -/
theorem size_of_exactness_count
    (hF : (ternary F).card = 3) (hn : 64 ≤ Fintype.card σ)
    (D t u v : ℕ) (hq : Fintype.card F = 2*t+3)
    (hD : 5 ≤ D) (fits : (D+1)/2 ≤ Fintype.card σ)
    (rank : ∀ (τ : Type) [Fintype τ] [DecidableEq τ],
      Fintype.card σ / 4 ≤ Fintype.card τ → Fintype.card τ ≤ Fintype.card σ →
      v * count (fun A : τ ⊕ ι → τ → F => ¬ExactThrough A t D) ≤
        u * Fintype.card (τ ⊕ ι → τ → F)) :
    v * count (Short (F := F) (ι := ι) (σ := σ) ((D+1)/2)) ≤
      32 * u * Fintype.card (ι → σ → F) := by
  classical
  apply proof_size_transfer hF hn D u v hD fits
  intro τ _ _ lo hi
  apply le_trans _ (rank τ lo hi)
  apply Nat.mul_le_mul_left
  rw [count_eq, count_eq]
  exact Nat.card_le_card_of_injective (fun a =>
    ⟨a.val,fun good => a.property (degree_exclusion a.val hq (by omega) good)⟩)
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

end
end TernaryLWE
