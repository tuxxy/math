import Mathlib

namespace SemaevShortRowRank

open scoped Classical

/-- Subtracting a direction outside the current row span cannot leave both
candidate rows in the span. -/
theorem row_or_shift_extends {K V : Type*}
    [Ring K] [AddCommGroup V] [Module K V]
    (span : Submodule K V) (row direction : V) (hdir : direction ∉ span) :
    row ∉ span ∨ row - direction ∉ span := by
  by_cases hrow : row ∈ span
  · right
    intro hshift
    apply hdir
    simpa using span.sub_mem hrow hshift
  · exact Or.inl hrow

/-- Over odd characteristic, the two corrections by a unit signed factor
cannot both leave a row inside a span omitting that factor column. -/
theorem row_add_or_sub_extends {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (span : Submodule K V) (row direction : V) (hdir : direction ∉ span)
    (htwo : (2 : K) ≠ 0) : row + direction ∉ span ∨ row - direction ∉ span := by
  have hdouble : (2 : K) • direction ∉ span := by
    intro h
    apply hdir
    simpa [smul_smul, inv_mul_cancel₀ htwo] using
      span.smul_mem ((2 : K)⁻¹) h
  have heq : row + direction - (2 : K) • direction = row - direction := by
    rw [two_smul]
    abel
  simpa [heq] using row_or_shift_extends span (row + direction) ((2 : K) • direction) hdouble

/-- Uniform group blinding with a fair Boolean shift gives at least one
rank-increasing input for each target at which the oracle returns a row. -/
theorem hit_count_le_rank_extension_count {K V G : Type*}
    [Ring K] [AddCommGroup V] [Module K V] [AddGroup G] [Fintype G]
    (span : Submodule K V) (direction : V) (hdir : direction ∉ span)
    (shift : G) (oracle : G → Option V) :
    let hits := Finset.univ.filter fun target => (oracle target).isSome
    let good := Finset.univ.filter fun input : G × Bool =>
      let move := if input.2 then shift else 0
      let change := if input.2 then direction else 0
      ∃ row, oracle (input.1 + move) = some row ∧ row - change ∉ span
    hits.card ≤ good.card := by
  classical
  intro hits good
  have hexists (target : G) (htarget : target ∈ hits) :
      ∃ input : G × Bool, input ∈ good ∧
        input.1 + (if input.2 then shift else 0) = target := by
    have hsome : (oracle target).isSome := (Finset.mem_filter.mp htarget).2
    obtain ⟨row, hrow⟩ := Option.isSome_iff_exists.mp hsome
    rcases row_or_shift_extends span row direction hdir with h | h
    · refine ⟨(target, false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      exact ⟨row, by simpa using hrow, by simpa using h⟩
    · refine ⟨(target - shift, true), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by simp⟩
      exact ⟨row, by simpa using hrow, by simpa using h⟩
  choose! select hgood htarget using hexists
  refine Finset.card_le_card_of_injOn select hgood ?_
  intro a ha b hb hab
  rw [← htarget a ha, ← htarget b hb, hab]

end SemaevShortRowRank
