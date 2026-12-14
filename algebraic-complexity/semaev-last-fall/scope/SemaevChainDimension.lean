import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace SemaevChainResearch

open Module

variable {K V₀ V₁ V₂ : Type*} [Field K]
  [AddCommGroup V₀] [Module K V₀] [Module.Finite K V₀]
  [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
  [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]

/-- If the middle space is larger than both neighbouring spaces combined,
some vectors in the kernel are outside the previous image. -/
theorem exists_kernel_outside_image_of_dimension
    (d₁ : V₁ →ₗ[K] V₀) (d₂ : V₂ →ₗ[K] V₁)
    (h : finrank K V₀ + finrank K V₂ < finrank K V₁) :
    ∃ v, d₁ v = 0 ∧ v ∉ LinearMap.range d₂ := by
  by_contra! hnone
  have hle : LinearMap.ker d₁ ≤ LinearMap.range d₂ := by
    intro v hv
    exact hnone v (LinearMap.mem_ker.mp hv)
  have hker := Submodule.finrank_mono hle
  have hrange₁ : finrank K (LinearMap.range d₁) ≤ finrank K V₀ :=
    Submodule.finrank_le _
  have hrange₂ : finrank K (LinearMap.range d₂) ≤ finrank K V₂ :=
    LinearMap.finrank_range_le _
  have hnull := LinearMap.finrank_range_add_finrank_ker d₁
  omega

/-- The two-link Koszul coefficient windows have this alternating dimension.
`A - 1` is the output width on each tested axis, and `B`, `C` are the
output degree bounds on the auxiliary and final variables. -/
theorem two_link_dimension_identity (A B C : ℤ) :
    ((A + 1)^2 * (B - 1) * (C + 1) + (A - 1)^2 * (B - 1) * (C - 1)) -
        (A - 1)^2 * (B + 1) * (C + 1) - (A + 1)^2 * (B - 3) * (C - 1) =
      8 * A * (B + C) - 4 * (A + 1)^2 := by
  ring

/-- In the stated window range the size obstruction is strictly positive. -/
theorem two_link_dimension_gap_pos {A B C : ℤ}
    (hA : 2 ≤ A) (hwide : A ≤ 2 * (B + C) - 3) :
    0 < 8 * A * (B + C) - 4 * (A + 1)^2 := by
  have hmult := mul_nonneg (show 0 ≤ A by omega)
    (show 0 ≤ 2 * (B + C) - 3 - A by omega)
  nlinarith only [hmult, hA]

/-- Apply the size obstruction once the three spaces have their rectangular
window dimensions. This conclusion requires no assumptions on the entries
of either linear map. -/
theorem two_link_extra_kernel (d₁ : V₁ →ₗ[K] V₀) (d₂ : V₂ →ₗ[K] V₁)
    {A B C : ℤ} (hA : 2 ≤ A) (hwide : A ≤ 2 * (B + C) - 3)
    (h₀ : (finrank K V₀ : ℤ) = (A - 1)^2 * (B + 1) * (C + 1))
    (h₁ : (finrank K V₁ : ℤ) =
      (A + 1)^2 * (B - 1) * (C + 1) + (A - 1)^2 * (B - 1) * (C - 1))
    (h₂ : (finrank K V₂ : ℤ) = (A + 1)^2 * (B - 3) * (C - 1)) :
    ∃ v, d₁ v = 0 ∧ v ∉ LinearMap.range d₂ := by
  apply exists_kernel_outside_image_of_dimension d₁ d₂
  have hgap := two_link_dimension_gap_pos hA hwide
  rw [← two_link_dimension_identity] at hgap
  rw [← h₁, ← h₀, ← h₂] at hgap
  omega

end SemaevChainResearch
