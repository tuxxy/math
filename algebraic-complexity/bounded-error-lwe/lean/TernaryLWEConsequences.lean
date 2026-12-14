import TernaryLWEDegree

/-! Ideal membership and the numerical last-fall bound on planted and
inconsistent instances. The grid equations used throughout the development
are literally Xᵢ^q - Xᵢ. -/
namespace TernaryLWE
open MvPolynomial SemaevLastFall TernaryLWEFilteredClosure
noncomputable section

variable {F σ ι : Type} [Field F] [Fintype F]

theorem field_equation (j : σ) : gridEquation (Finset.univ : Finset F) j =
    (X j : MvPolynomial σ F) ^ Fintype.card F - X j := by
  let q := Fintype.card F
  have large : 1 < q := Fintype.one_lt_card
  have mono : ((Polynomial.X : Polynomial F)^q - Polynomial.X).Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    exact_mod_cast large
  have iden : ∏ c : F, (Polynomial.X - Polynomial.C c) =
      (Polynomial.X : Polynomial F)^q - Polynomial.X := by
    have r := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq mono
      (by rw [FiniteField.roots_X_pow_card_sub_X, Polynomial.natDegree_X_pow_sub_X large]
          exact Finset.card_univ)
    rw [FiniteField.roots_X_pow_card_sub_X] at r
    rw [Finset.prod_eq_multiset_prod]
    exact r
  simpa only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    map_pow, algebraMap_eq, gridEquation] using
    congrArg (Polynomial.aeval (X j : MvPolynomial σ F)) iden

variable [Fintype σ] [Fintype ι] [DecidableEq F]

def solves (A : ι → σ → F) (b : ι → F) (x : σ → F) : Prop :=
  ∀ i, eval x (sample (A i) (b i)) = 0

def upper (F σ : Type) [Fintype F] [Fintype σ] :=
  Fintype.card σ * (Fintype.card F - 1) + 3

/-- Interpolate one multiplier per row, choosing a nonzero row at
each grid point which is not a solution. -/
theorem derive_vanishing (A : ι → σ → F) (b : ι → F) (p : MvPolynomial σ F)
    (h : ∀ x, solves A b x → eval x p = 0) :
    p ∈ cappedSpace (system A b) (max (upper F σ) p.totalDegree) := by
  classical
  let f := fun i => sample (A i) (b i)
  have ex (x : σ → F) : ∃ w : ι → F, ∑ i, w i * eval x (f i) = eval x p := by
    by_cases hz : ∀ i, eval x (f i) = 0
    · exact ⟨0, by simp [h x hz]⟩
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    exact ⟨Pi.single i (eval x p / eval x (f i)), by
      simp [Pi.single_apply, ite_mul, div_mul_cancel₀ _ hi]⟩
  choose w hw using ex
  let a := fun i => gridInterpolant (Finset.univ : Finset F)
      (fun x : σ → ↥(Finset.univ : Finset F) => w (fun j => (x j).val) i)
  have ha (x : σ → F) (i : ι) : eval x (a i) = w x i :=
    eval_gridInterpolant _ _ (fun j => ⟨x j,Finset.mem_univ _⟩)
  let d := max (upper F σ) p.totalDegree
  have hd : 3 ≤ d := by unfold d upper; omega
  have term : ∑ i, a i * f i ∈ cappedSpace (system A b) d := by
    apply Submodule.sum_mem
    intro i _
    apply mul_mem_cappedSpace (mem_cappedSpace_of_input (Or.inl ⟨i,rfl⟩)
      ((sample_degree _ _).trans hd))
    apply (totalDegree_mul _ _).trans
    apply le_trans _ (le_max_left _ _)
    have deg : (a i).totalDegree ≤ Fintype.card σ * (Fintype.card F - 1) := by
      unfold a
      apply (totalDegree_gridInterpolant_le _ _).trans
      rw [Finset.card_univ]
    exact Nat.add_le_add deg (sample_degree _ _)
  have corr : p - ∑ i, a i * f i ∈ directSpan (system A b) d := by
    apply grid_direct
    · exact (totalDegree_sub _ _).trans (max_le (le_max_right _ _)
        (totalDegree_le_of_mem_cappedSpace term))
    · ext x
      simp only [values_at, map_sub, map_sum, map_mul, ha, hw, sub_self, Pi.zero_apply]
  simpa only [sub_add_cancel] using Submodule.add_mem _ (directSpan_le_cappedSpace _ _ corr) term

theorem upper_spec (A : ι → σ → F) (b : ι → F) :
    IsLastFallBound (system A b) (upper F σ) := by
  intro p hp
  apply derive_vanishing
  intro x hx
  have incl : Ideal.span (system A b) ≤ RingHom.ker (eval x) := by
    rw [Ideal.span_le]
    intro a ha
    rcases ha with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact hx i
    · exact eval_gridEquation_eq_zero _ _ _ (Finset.mem_univ _)
  exact incl hp

theorem missing (A : ι → σ → F) (b : ι → F) (D : ℕ) (hD : 3 ≤ D)
    (p : MvPolynomial σ F) (hard : Hard (system A) D)
    (nz : p ≠ 0) (short : p.totalDegree ≤ 2)
    (vanish : ∀ x, solves A b x → eval x p = 0) :
    p ∈ Ideal.span (system A b) ∧ p ∉ cappedSpace (system A b) D ∧
      D < lastFallDegree (system A b) := by
  have ideal : p ∈ Ideal.span (system A b) :=
    cappedSpace_le_ideal _ _ (derive_vanishing A b p vanish)
  have miss : p ∉ cappedSpace (system A b) D := fun h => nz (hard b _ h short)
  exact ⟨ideal,miss,lastFallBound_ge_of_missing (D := D+1) ideal (by omega) miss
    (lastFallDegree_spec _ ⟨_,upper_spec A b⟩)⟩

theorem unsat (A : ι → σ → F) (b : ι → F) (D : ℕ) (hD : 3 ≤ D)
    (hard : Hard (system A) D) (empty : ∀ x, ¬solves A b x) :
    1 ∈ Ideal.span (system A b) ∧ 1 ∉ cappedSpace (system A b) D ∧
      D < lastFallDegree (system A b) :=
  missing A b D hD 1 hard one_ne_zero (by simp) fun x hx => (empty x hx).elim

theorem planted (A : ι → σ → F) (b : ι → F) (s : σ → F) (i : σ) (D : ℕ) (hD : 3 ≤ D)
    (hard : Hard (system A) D) (unique : ∀ x, solves A b x → x = s) :
    X i - C (s i) ∈ Ideal.span (system A b) ∧
      X i - C (s i) ∉ cappedSpace (system A b) D ∧
      D < lastFallDegree (system A b) := by
  apply missing A b D hD _ hard
  · intro h
    have he := congrArg MvPolynomial.totalDegree (sub_eq_zero.mp h)
    simp at he
  · exact (totalDegree_sub _ _).trans (by simp)
  · intro x hx
    simp [unique x hx]

end
end TernaryLWE
