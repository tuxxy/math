import SemaevCapped
import LWEImports

/-!
# Capped closure from strict direct representations

The rank argument in the accompanying note supplies the strictness
hypothesis. This file checks that an arbitrary sequence of capped
multiplications and linear combinations obeys the resulting obstruction.
-/

namespace TernaryLWECappedDegree

open MvPolynomial SemaevLastFall

variable {F σ ι : Type*} [Field F] [Fintype ι]

local notation "Row" => MvPolynomial σ F

noncomputable def direct (f : ι → Row) : (ι → Row) →ₗ[F] Row where
  toFun a := ∑ i, a i * f i
  map_add' a b := by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Pi.smul_apply, Finset.smul_sum]

noncomputable def directSpace (f : ι → Row) (budget : ℕ) : Submodule F Row :=
  (Submodule.pi Set.univ fun _ : ι => restrictTotalDegree σ F budget).map (direct f)

theorem mem_directSpace (f : ι → Row) (budget : ℕ) (p : Row) :
    p ∈ directSpace f budget ↔
      ∃ a : ι → Row, (∀ i, (a i).totalDegree ≤ budget) ∧ (∑ i, a i * f i) = p := by
  classical
  simp [directSpace, Submodule.mem_map, Submodule.mem_pi, mem_restrictTotalDegree, direct]

/-- The existence of strict direct representations suffices to exclude
nonzero rows below degree three under arbitrary capped reuse. -/
theorem eq_zero_of_mem_cappedSpace (f : ι → Row) (extra : Set Row) (budget : ℕ)
    (above : ∀ p ∈ extra, budget + 3 < p.totalDegree)
    (strict : ∀ g ∈ directSpace f budget, g ≠ 0 →
      ∃ a : ι → Row, (∑ i, a i * f i) = g ∧
        3 ≤ g.totalDegree ∧ ∀ i, (a i).totalDegree + 3 ≤ g.totalDegree)
    {p : Row} (hp : p ∈ cappedSpace (Set.range f ∪ extra) (budget + 3))
    (degree : p.totalDegree ≤ 2) : p = 0 := by
  classical
  have closure : cappedSpace (Set.range f ∪ extra) (budget + 3) ≤ directSpace f budget := by
    apply cappedSpace_le
    · intro g hg hgdeg
      rcases hg with ⟨i, rfl⟩ | he
      · refine (mem_directSpace f budget _).2 ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
        · intro j
          by_cases h : j = i <;> simp [h]
        · simp [ite_mul]
      · exact False.elim ((not_lt_of_ge hgdeg) (above g he))
    · intro u g hg fits
      by_cases hu : u = 0
      · simp [hu]
      by_cases hg₀ : g = 0
      · simp [hg₀]
      obtain ⟨a, ha, _, degreeBounds⟩ := strict g hg hg₀
      have degreeSum := totalDegree_mul_of_isDomain hu hg₀
      rw [degreeSum] at fits
      refine (mem_directSpace f budget _).2 ⟨fun i => u * a i, ?_, ?_⟩
      · intro i
        apply (totalDegree_mul _ _).trans
        have hstrict := degreeBounds i
        omega
      · rw [← ha, Finset.mul_sum]
        simp only [mul_assoc]
  by_contra h
  obtain ⟨_, _, hstrict, _⟩ := strict p (closure hp) h
  omega

end TernaryLWECappedDegree
