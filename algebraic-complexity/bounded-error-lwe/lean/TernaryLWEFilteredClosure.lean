import SemaevCapped
import LWEImports

/-!
# Degree-capped reuse in a filtered quotient

Strict representations in the quotient and bounded division for its kernel
imply that reuse adds no rows to the span of direct input multiples.
-/

namespace TernaryLWEFilteredClosure

open MvPolynomial SemaevLastFall

variable {F σ ι R : Type*} [Field F] [Fintype ι] [CommRing R] [Algebra F R]

local notation "Row" => MvPolynomial σ F

noncomputable def directSpan (inputs : Set Row) (cap : ℕ) : Submodule F Row :=
  Submodule.span F
    {p | ∃ u v, v ∈ inputs ∧ p = u * v ∧ p.totalDegree ≤ cap}

theorem directSpan_le_cappedSpace (inputs : Set Row) (cap : ℕ) :
    directSpan inputs cap ≤ cappedSpace inputs cap := by
  apply Submodule.span_le.2
  rintro p ⟨u, v, hv, rfl, hcap⟩
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv₀ : v = 0
  · simp [hv₀]
  have hdeg := totalDegree_mul_of_isDomain hu hv₀
  exact mul_mem_cappedSpace (mem_cappedSpace_of_input hv (by omega)) hcap

noncomputable def targetCombination (f : ι → R) : (ι → R) →ₗ[F] R where
  toFun a := ∑ i, a i * f i
  map_add' a b := by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Pi.smul_apply, Finset.smul_sum]

noncomputable def targetSpan (f : ι → R) (filtration : ℕ → Submodule F R)
    (budget : ℕ) : Submodule F R :=
  (Submodule.pi Set.univ fun _ : ι => filtration budget).map (targetCombination f)

theorem mem_targetSpan (f : ι → R) (filtration : ℕ → Submodule F R)
    (budget : ℕ) (g : R) :
    g ∈ targetSpan f filtration budget ↔
      ∃ a : ι → R, (∀ i, a i ∈ filtration budget) ∧ (∑ i, a i * f i) = g := by
  classical
  simp [targetSpan, Submodule.mem_map, Submodule.mem_pi, targetCombination]

theorem cappedSpace_eq_directSpan
    (f : ι → Row) (extra : Set Row) (budget : ℕ)
    (π : Row →ₐ[F] R) (degree : R → ℕ) (filtration : ℕ → Submodule F R)
    (mem_filtration : ∀ u d, u ∈ filtration d ↔ degree u ≤ d)
    (degree_one : degree 1 = 0)
    (degree_mul : ∀ a b, degree (a * b) ≤ degree a + degree b)
    (degree_project : ∀ p, degree (π p) ≤ p.totalDegree)
    (degree_input : ∀ i, (f i).totalDegree ≤ 3)
    (project_extra : ∀ p ∈ extra, π p = 0)
    (strict : ∀ g ∈ targetSpan (π ∘ f) filtration budget, g ≠ 0 →
      ∃ a : ι → R, (∑ i, a i * π (f i)) = g ∧
        ∀ i, degree (a i) + 3 ≤ degree g)
    (lift : ∀ u : R, ∃ p : Row, π p = u ∧ p.totalDegree ≤ degree u)
    (kernel : ∀ p : Row, π p = 0 → p.totalDegree ≤ budget + 3 →
      p ∈ directSpan (Set.range f ∪ extra) (budget + 3)) :
    cappedSpace (Set.range f ∪ extra) (budget + 3) =
      directSpan (Set.range f ∪ extra) (budget + 3) := by
  classical
  let W := targetSpan (π ∘ f) filtration budget
  have closure : cappedSpace (Set.range f ∪ extra) (budget + 3) ≤
      W.comap π.toLinearMap := by
    apply cappedSpace_le
    · intro p hp _
      change π p ∈ W
      rcases hp with ⟨i, rfl⟩ | he
      · apply (mem_targetSpan _ _ _ _).2
        refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
        · intro j
          by_cases h : j = i
          · simp [h, mem_filtration, degree_one]
          · simp [h]
        · simp [ite_mul]
      · simp [project_extra p he]
    · intro u g hg hcap
      change π (u * g) ∈ W
      change π g ∈ W at hg
      by_cases hg₀ : π g = 0
      · simp [hg₀]
      by_cases hu : u = 0
      · simp [hu]
      have hg_nonzero : g ≠ 0 := by
        intro hz
        exact hg₀ (by simp [hz])
      obtain ⟨a, ha, hbudget⟩ := strict (π g) hg hg₀
      have hsum := totalDegree_mul_of_isDomain hu hg_nonzero
      apply (mem_targetSpan _ _ _ _).2
      refine ⟨fun i => π u * a i, ?_, ?_⟩
      · intro i
        rw [mem_filtration]
        change degree (π u * a i) ≤ budget
        have hprod := degree_mul (π u) (a i)
        have hdu := degree_project u
        have hdg := degree_project g
        have ha' := hbudget i
        omega
      · simp only [Function.comp_apply, mul_assoc]
        rw [← Finset.mul_sum, ha, map_mul]
  apply le_antisymm ?_ (directSpan_le_cappedSpace _ _)
  intro r hr
  have hrdegree := totalDegree_le_of_mem_cappedSpace hr
  obtain ⟨a, ha, hsum⟩ := (mem_targetSpan _ _ _ _).1 (closure hr)
  choose u hu hdeg using fun i => lift (a i)
  let p := ∑ i, u i * f i
  have hp : p ∈ directSpan (Set.range f ∪ extra) (budget + 3) := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.subset_span
    refine ⟨u i, f i, Or.inl (Set.mem_range_self i), rfl, ?_⟩
    have hdi := (mem_filtration _ _).1 (ha i)
    have hfi := degree_input i
    have hui := hdeg i
    exact (totalDegree_mul (u i) (f i)).trans (by omega)
  have hpd := totalDegree_le_of_mem_cappedSpace (directSpan_le_cappedSpace _ _ hp)
  have hmap : π p = π r := by
    simpa [p, hu] using hsum
  have hdifference : r - p ∈ directSpan (Set.range f ∪ extra) (budget + 3) := by
    refine kernel (r - p) (by simp [hmap]) ?_
    exact (totalDegree_sub r p).trans (max_le hrdegree hpd)
  simpa only [sub_add_cancel] using Submodule.add_mem _ hdifference hp

end TernaryLWEFilteredClosure
