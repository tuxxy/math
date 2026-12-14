import SemaevRecursiveSource
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Finite counting for affine-target relation collectors

The algebraic bounds on a test's exceptional values are supplied separately.
Here we check their transfer through a change of target, the exceptional
transcript count, and the difference-incidence estimate for mixed tests.
-/

namespace IndexCalculusTranscript

open Finset

section Probes

variable {Secret Input Query : Type*}

/-- Every target involved in a bijective change of the unknown has the same
exception count as the original target parameter. -/
theorem exceptional_preimage_card [Fintype Secret] [DecidableEq Input]
    (e : Secret ≃ Input) (bad : Finset Input) :
    ((univ : Finset Secret).filter fun s => e s ∈ bad).card = bad.card := by
  have hmap : ((univ : Finset Secret).filter fun s => e s ∈ bad).map e.toEmbedding = bad := by
    ext a
    constructor
    · intro ha
      obtain ⟨s, hs, rfl⟩ := mem_map.mp ha
      exact (mem_filter.mp hs).2
    · intro ha
      apply mem_map.mpr
      refine ⟨e.symm a, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa only [e.apply_symm_apply] using ha
      · exact e.apply_symm_apply a
  calc
    ((univ : Finset Secret).filter fun s => e s ∈ bad).card =
        (((univ : Finset Secret).filter fun s => e s ∈ bad).map e.toEmbedding).card :=
      (card_map _).symm
    _ = bad.card := congrArg Finset.card hmap

/-- On the fixed default path, either a test deviated from its default
answer or success came from the single scalar guessed on that path. -/
theorem success_card_le [DecidableEq Secret] (queries : Finset Query) (bad : Query → Finset Secret)
    (success : Finset Secret) (defaultGuess : Secret)
    (hpath : success ⊆ insert defaultGuess (queries.biUnion bad)) :
    success.card ≤ 1 + ∑ j ∈ queries, (bad j).card := by
  calc
    success.card ≤ (insert defaultGuess (queries.biUnion bad)).card := card_le_card hpath
    _ ≤ (queries.biUnion bad).card + 1 := card_insert_le _ _
    _ ≤ 1 + ∑ j ∈ queries, (bad j).card := by
      have h := card_biUnion_le (s := queries) (t := bad)
      omega

/-- A subpower number of answer strings for unrestricted decisions costs
only that factor in the success count. -/
theorem success_card_le_with_answer_strings [DecidableEq Secret]
    (strings : Finset Query) (successFor : Query → Finset Secret)
    (success : Finset Secret) (bound : ℕ)
    (hcover : success ⊆ strings.biUnion successFor)
    (hbound : ∀ s ∈ strings, (successFor s).card ≤ bound) :
    success.card ≤ strings.card * bound := by
  calc
    success.card ≤ (strings.biUnion successFor).card := card_le_card hcover
    _ ≤ ∑ s ∈ strings, (successFor s).card := card_biUnion_le
    _ ≤ ∑ _s ∈ strings, bound := sum_le_sum hbound
    _ = strings.card * bound := sum_const_nat fun _ _ => rfl

end Probes

section Affine

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- A nonzero change of slope does not increase the number of exceptional
secrets for a probe. -/
theorem affine_exceptional_card (a b : K) (ha : a ≠ 0) (bad : Finset K) :
    ((univ : Finset K).filter fun x => a * x + b ∈ bad).card = bad.card := by
  let e : K ≃ K := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  exact exceptional_preimage_card e bad

/-- Two different affine handles can agree on at most one secret. -/
theorem affine_collision_card (a b c d : K) (different : (a, b) ≠ (c, d)) :
    ((univ : Finset K).filter fun x => a * x + b = c * x + d).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  have ex := (mem_filter.mp hx).2
  have ey := (mem_filter.mp hy).2
  have hne : a - c ≠ 0 := by
    intro h
    have ha := sub_eq_zero.mp h
    have hb : b = d := by simpa only [ha, add_right_inj] using ex
    exact different (Prod.ext ha hb)
  have heq : (a - c) * (x - y) = 0 := by linear_combination ex - ey
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hne)

end Affine

section PartialRelations

variable {K Point Row : Type*} [CommRing K]

/-- Linear combinations of formal affine relations cannot isolate the
challenge. Eliminating every point column also eliminates its challenge
coefficient, whether the columns are ordinary factors or residuals. -/
theorem challenge_coefficient_vanishes
    (points : Finset Point) (rows : Finset Row)
    (coef : Row → Point → K) (slope : Point → K)
    (weight rhs : Row → K)
    (hrelation : ∀ i ∈ rows, rhs i = ∑ j ∈ points, coef i j * slope j)
    (helim : ∀ j ∈ points, ∑ i ∈ rows, weight i * coef i j = 0) :
    ∑ i ∈ rows, weight i * rhs i = 0 := by
  calc
    ∑ i ∈ rows, weight i * rhs i =
        ∑ i ∈ rows, ∑ j ∈ points, (weight i * coef i j) * slope j := by
      apply sum_congr rfl
      intro i hi
      rw [hrelation i hi, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_assoc]
    _ = ∑ j ∈ points, (∑ i ∈ rows, weight i * coef i j) * slope j := by
      simp only [sum_mul]
      rw [sum_comm]
    _ = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [helim j hj, zero_mul]

end PartialRelations

section Incidences

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- If distinct ordered pairs at any one nonzero difference have at most B
incidences, summing over the allowed differences bounds the number of pairs.
For curve probes the fibre bound comes from intersections of translates. -/
theorem pair_count_le (points differences : Finset G) (B : ℕ)
    (hmap : ∀ a ∈ points, ∀ b ∈ points, a ≠ b → a - b ∈ differences)
    (hfiber : ∀ d ∈ differences,
      (points.offDiag.filter fun ab => ab.1 - ab.2 = d).card ≤ B) :
    points.card * (points.card - 1) ≤ differences.card * B := by
  have maps : (points.offDiag : Set (G × G)).MapsTo (fun ab => ab.1 - ab.2) differences := by
    intro ab h
    obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp h
    exact hmap ab.1 ha ab.2 hb hne
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← offDiag_card]
  calc
    points.offDiag.card =
        ∑ d ∈ differences, (points.offDiag.filter fun ab => ab.1 - ab.2 = d).card :=
      card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _d ∈ differences, B := sum_le_sum hfiber
    _ = differences.card * B := sum_const_nat fun _ _ => rfl

end Incidences

section TerminalSource

open Polynomial SemaevLastFall

/-- The two coefficients in the actual terminal Semaev row used by the
scalar feedback example. -/
theorem terminal_source_coefficients {F : Type*} [CommRing F]
    (W : WeierstrassCurve F) (t : F) :
    let f := ternarySemaevPolynomial (W.map C) (mapSemaevPair C (t, 1)) (X, 1)
    ((f.coeff 2).coeff 2 = 1) ∧ ((f.coeff 1).coeff 2 = -(2 * t)) := by
  have face := (ternaryBivariateCoefficientLedger W (t, 1)).2
  rw [ternaryPolynomialAtInfinity] at face
  have expand : (C t - C (1 : F) * X) ^ 2 = C (t ^ 2) - C (2 * t) * X + X ^ 2 := by
    simp only [map_one, map_mul, map_ofNat, map_pow]
    ring
  rw [expand] at face
  have zero {i : ℕ} (hi : i ≠ 0) : (C t ^ 2).coeff i = 0 := by
    rw [← map_pow, coeff_C]
    simp [hi]
  exact ⟨by simpa [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, zero] using face 2,
    by simpa [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, zero] using face 1⟩

/-- Rescaling a row by its selected coefficient doubles the exponent of an
already present scalar factor. The selected coefficient of the seed is one. -/
theorem rescale_by_selected_coefficient {F V : Type*} [CommRing F]
    [AddCommMonoid V] [Module F V] (read : V →ₗ[F] F) (seed : V)
    (hseed : read seed = 1) (t : F) (e : ℕ) :
    read (t ^ e • seed) • (t ^ e • seed) = t ^ (2 * e) • seed := by
  rw [map_smul, hseed, smul_eq_mul, mul_one, smul_smul, ← pow_add, two_mul]

end TerminalSource

end IndexCalculusTranscript
