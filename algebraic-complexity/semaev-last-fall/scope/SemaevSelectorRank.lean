import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A compiled witness selector needs many independent columns when each path has few targets. -/

open Matrix
open scoped Classical

namespace SemaevSelectorRank

variable {K targets paths : Type*} [Field K] [Fintype targets]

theorem card_successful_targets_le_rank_mul (M : Matrix targets paths K)
    (successful : Finset targets) (d : ℕ)
    (hpath : ∀ j, (Finset.univ.filter fun i => M i j ≠ 0).card ≤ d)
    (hsuccess : ∀ i ∈ successful, ∃ j, M i j ≠ 0) :
    successful.card ≤ M.rank * d := by
  classical
  let support (v : targets → K) := Finset.univ.filter fun i => v i ≠ 0
  obtain ⟨basis, hcolumns, hcard, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K (Set.range M.col)
  have hcover : successful ⊆ basis.biUnion support := by
    intro i hi
    obtain ⟨j, hvalue⟩ := hsuccess i hi
    by_contra hmissing
    let coordinate : (targets → K) →ₗ[K] K := LinearMap.proj i
    have hker : Submodule.span K (basis : Set (targets → K)) ≤ coordinate.ker := by
      apply Submodule.span_le.mpr
      intro v hv
      change v i = 0
      by_contra hvi
      exact hmissing (Finset.mem_biUnion.mpr ⟨v, hv, by simp [support, hvi]⟩)
    have hcol : M.col j ∈ Submodule.span K (Set.range M.col) :=
      Submodule.subset_span (Set.mem_range_self j)
    rw [← hspan] at hcol
    exact hvalue (hker hcol)
  have hsize (v : targets → K) (hv : v ∈ basis) : (support v).card ≤ d := by
    obtain ⟨j, rfl⟩ := hcolumns hv
    exact hpath j
  calc
    successful.card ≤ (basis.biUnion support).card := Finset.card_le_card hcover
    _ ≤ basis.card * d := Finset.card_biUnion_le_card_mul basis support d hsize
    _ = M.rank * d := by rw [hcard, Matrix.finrank_span_range_col]

theorem card_successful_targets_le_factor_size_mul {pieces : Type*}
    [Fintype pieces] [Finite paths]
    (L : Matrix targets pieces K) (R : Matrix pieces paths K)
    (successful : Finset targets) (d : ℕ)
    (hpath : ∀ j, (Finset.univ.filter fun i => (L * R) i j ≠ 0).card ≤ d)
    (hsuccess : ∀ i ∈ successful, ∃ j, (L * R) i j ≠ 0) :
    successful.card ≤ Fintype.card pieces * d := by
  refine (card_successful_targets_le_rank_mul (L * R) successful d hpath hsuccess).trans ?_
  exact Nat.mul_le_mul_right d ((L.rank_mul_le_left R).trans L.rank_le_card_width)

/-- Support size is bounded by the rank times both degree bounds of the
bipartite support graph. This applies after deleting heavy rows and columns. -/
theorem card_entries_le_rank_mul_degrees [Fintype paths] (M : Matrix targets paths K)
    (rowDegree colDegree : ℕ)
    (hrow : ∀ i, (Finset.univ.filter fun j => M i j ≠ 0).card ≤ rowDegree)
    (hcol : ∀ j, (Finset.univ.filter fun i => M i j ≠ 0).card ≤ colDegree) :
    (Finset.univ.filter fun ij : targets × paths => M ij.1 ij.2 ≠ 0).card ≤
      M.rank * rowDegree * colDegree := by
  classical
  let active : Finset paths := Finset.univ.filter fun j => ∃ i, M i j ≠ 0
  let entries (j : paths) : Finset (targets × paths) :=
    (Finset.univ.filter fun i => M i j ≠ 0).image fun i => (i, j)
  have hactive : active.card ≤ M.rank * rowDegree := by
    rw [← Matrix.rank_transpose M]
    apply card_successful_targets_le_rank_mul Mᵀ active rowDegree hrow
    intro j hj
    simpa [active] using hj
  have hcover :
      (Finset.univ.filter fun ij : targets × paths => M ij.1 ij.2 ≠ 0) ⊆
        active.biUnion entries := by
    intro ⟨i, j⟩ hmem
    have hn : M i j ≠ 0 := (Finset.mem_filter.mp hmem).2
    exact Finset.mem_biUnion.mpr
      ⟨j, by simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hn⟩,
        Finset.mem_image.mpr ⟨i, by simp [hn], rfl⟩⟩
  calc
    _ ≤ (active.biUnion entries).card := Finset.card_le_card hcover
    _ ≤ active.card * colDegree :=
      Finset.card_biUnion_le_card_mul active entries colDegree fun j _ =>
        (Finset.card_image_le).trans (hcol j)
    _ ≤ M.rank * rowDegree * colDegree := Nat.mul_le_mul_right colDegree hactive

end SemaevSelectorRank
