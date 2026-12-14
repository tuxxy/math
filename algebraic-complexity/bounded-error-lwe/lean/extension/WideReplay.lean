import WideInputs

/-! Replay wide sample equations after restriction. A displayed input
of degree above the cap must have few active coordinates after the mask.
Multiply in one extra root at a time, normalizing between steps. -/
namespace TernaryLWE.Extension.Wide
open MvPolynomial SemaevLastFall TernaryLWEProofSize
open scoped Classical
noncomputable section

variable {F σ τ ι : Type} [Field F] [Fintype σ] [Fintype τ]


variable [DecidableEq F] {D s : ℕ} {A : ι → σ → F} {b : ι → F}

lemma grid_nonempty (F : Type) [Field F] [DecidableEq F] : (ternary F).Nonempty :=
  ⟨0,by simp [ternary]⟩

lemma grid_zero (hF : (ternary F).card = 3) {f : MvPolynomial σ F}
    (h : ∀ x, (∀ i, x i ∈ ternary F) → eval x f = 0) : gridNormal (ternary F) f = 0 := by
  have eq := gridNormal_eq_of_eval_eq (ternary F) (grid_nonempty F) f 0
    (by intro x hx; rw [h x hx,map_zero])
  rw [eq,normal_small hF _ (by simp)]

omit [Fintype σ] in
lemma projected_grid (hF : (ternary F).card = 3) (e : τ ↪ σ) (j : σ)
    (S : Finset F) (inc : ternary F ⊆ S) :
    gridNormal (ternary F) (killCompl e.injective (gridEquation S j)) = 0 := by
  apply grid_zero hF
  intro x hx
  have ok : eval x (killCompl e.injective (X j : MvPolynomial σ F)) ∈ ternary F := by
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [kill_X,eval_X]
      exact hx i
    rw [kill_out e j h,map_zero]
    simp [ternary]
  rw [gridEquation,map_prod,map_prod]
  exact Finset.prod_eq_zero (inc ok) (by simp)

variable [DecidableEq σ]

lemma replay_factors (hF : (ternary F).card = 3) (hd : 3 ≤ D)
    (i : ι) (few : 2*(active (A i)).card + 1 ≤ D)
    (V : Finset F) (inc : ternary F ⊆ V) :
    gridNormal (ternary F) (input (A i) (b i) V) ∈ cappedSpace (augmented A b) D := by
  have ng := grid_nonempty F
  have grid (j : σ) : gridEquation (ternary F) j ∈ augmented A b := Or.inr ⟨j,rfl⟩
  have steps (U : Finset F) :
      gridNormal (ternary F) (input (A i) (b i) (U ∪ ternary F)) ∈
        cappedSpace (augmented A b) D := by
    induction U using Finset.induction_on with
    | empty =>
      rw [Finset.empty_union,ternary_input hF]
      exact gridNormal_mem_of_mem _ ng (by omega) grid
        (mem_cappedSpace_of_input (Or.inl ⟨i,rfl⟩) ((sample_degree _ _).trans hd))
    | @insert r T hr ih =>
      rw [Finset.insert_union]
      by_cases existsAlready : r ∈ T ∪ ternary F
      · rw [Finset.insert_eq_of_mem existsAlready]
        exact ih
      let g := form (A i) - C (b i) + C r
      let z := input (A i) (b i) (T ∪ ternary F)
      have deg : g.totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le
          ((totalDegree_sub _ _).trans (max_le (form_degree _) (by simp))) (by simp))
      have sm := totalDegree_normal_of_small_support _ ng z (active (A i)).card
        (fun l hl => Finset.card_le_card ((support_subset_vars_of_mem_support hl).trans
          (vars_input _ _ _)))
      have pay : g * gridNormal (ternary F) z ∈ cappedSpace (augmented A b) D := by
        apply mul_mem_cappedSpace ih
        apply (totalDegree_mul _ _).trans
        rw [hF] at sm
        unfold z at sm
        omega
      have eq : input (A i) (b i) (insert r (T ∪ ternary F)) = g * z :=
        Finset.prod_insert existsAlready
      have same : gridNormal (ternary F) (g * z) =
          gridNormal (ternary F) (g * gridNormal (ternary F) z) := by
        apply gridNormal_eq_of_eval_eq _ ng
        intro x hx
        rw [map_mul,map_mul,eval_gridNormal _ _ _ hx]
      rw [eq,same]
      exact gridNormal_mem_of_mem _ ng (by omega) grid pay
  simpa only [Finset.union_eq_left.mpr inc] using steps V

variable [Fintype F] [CharP F (Fintype.card F)]

theorem replay_input (hF : (ternary F).card = 3) (hd : 3 ≤ D) (pos : 0 < s)
    (bound : 2*s ≤ D+1) (i : ι) (V : Finset F) (inc : ternary F ⊆ V)
    (small : ∀ e ∈ (input (A i) (b i) V).support, e.support.card < s) :
    gridNormal (ternary F) (input (A i) (b i) V) ∈ cappedSpace (augmented A b) D := by
  by_cases univ : V = Finset.univ
  · have eq : gridNormal (ternary F) (input (A i) (b i) V) = 0 := by
      apply grid_zero hF
      intro x _
      rw [input_iff,univ]
      exact Finset.mem_univ _
    rw [eq]
    exact Submodule.zero_mem _
  have lt := lt_of_le_of_ne (Finset.card_le_univ V) (fun h => univ (Finset.eq_univ_of_card V h))
  by_cases le : V.card ≤ D
  · exact gridNormal_mem_of_mem _ (grid_nonempty F) (by omega) (fun j => Or.inr ⟨j,rfl⟩)
      (pay_dvd (Or.inl ⟨i,rfl⟩) (input_dvd hF _ _ inc) ((input_degree _ _ _).trans le))
  have few := active_small _ _ _ lt pos (by omega) small
  exact replay_factors hF hd i (by omega) V inc

end
end TernaryLWE.Extension.Wide
