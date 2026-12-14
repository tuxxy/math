import LWEImports

namespace SemaevChainResearch

/-- Every affine linear check, homogenized to degree one in each projective
coordinate, vanishes whenever two distinct denominator coordinates are zero. -/
theorem linear_check_vanishes_at_two_infinities
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a x z : ι → R) (b : R) {i j : ι}
    (hij : i ≠ j) (hi : z i = 0) (hj : z j = 0) :
    (∑ ℓ, a ℓ * x ℓ * ∏ m ∈ Finset.univ.erase ℓ, z m) -
        b * ∏ ℓ, z ℓ = 0 := by
  have hconstant : ∏ m : ι, z m = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hlinear : (∑ ℓ, a ℓ * x ℓ * ∏ m ∈ Finset.univ.erase ℓ, z m) = 0 := by
    apply Finset.sum_eq_zero
    intro ℓ _
    have hprod : ∏ m ∈ Finset.univ.erase ℓ, z m = 0 := by
      by_cases h : i = ℓ
      · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h ▸ hij.symm, Finset.mem_univ j⟩) hj
      · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩) hi
    rw [hprod, mul_zero]
  rw [hlinear, hconstant, mul_zero, sub_zero]

end SemaevChainResearch
