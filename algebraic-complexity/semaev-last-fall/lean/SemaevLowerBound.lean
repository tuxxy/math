module

public import SemaevGridReduction
public import SemaevSamplingProjection
public import SemaevGridReadout
public import SemaevEllipticSampling
public import SemaevSourceFaces

/-!
# Assembly of the lower bound on the original finite sampling space

The cap, grid, solution projection, ideal witness, and last-fall degree
are the concrete ones in the paper. The coefficient-test implication and
the correctness and failure probability of the specialized readout are
explicit inputs to this assembly.
-/

@[expose] public section

namespace SemaevLastFall

open MvPolynomial

noncomputable section

/-- The source's individual degree `d = 2^(r-1)`. -/
def paperSourceDegree (r : ℕ) : ℕ := 2 ^ (r - 1)

/-- The number `K` of high coordinates permitted by the mask. -/
def paperMaskCount (r : ℕ) : ℕ := (r - 1) / 2

/-- The threshold `C` immediately below the high threshold. -/
def paperMaskCutoff (r : ℕ) : ℕ := paperGridSize r / 2 - 2 * paperSourceDegree r

/-- The lower cutoff `D₀` in Theorem 1. -/
def paperLowerCap (r : ℕ) : ℕ :=
  (paperMaskCount r + 1) * (paperGridSize r / 2 - paperSourceDegree r)

theorem paperLowerCap_scale {r : ℕ} (arity : 4 ≤ r) :
    (r - 2) * paperGridSize r ≤ 4 * paperLowerCap r := by
  have grid : paperGridSize r = r * paperSourceDegree r := rfl
  obtain ⟨e, he⟩ : ∃ e, paperSourceDegree r = 2 * e := by
    refine ⟨2 ^ (r - 2), ?_⟩
    have idx : r - 1 = (r - 2) + 1 := by omega
    rw [paperSourceDegree, idx, pow_succ']
  have even : 2 * (paperGridSize r / 2) = paperGridSize r := by
    have shape : paperGridSize r = 2 * (r * e) := by rw [grid, he]; ring
    omega
  have room : 4 * paperSourceDegree r ≤ paperGridSize r :=
    grid ▸ Nat.mul_le_mul_right _ arity
  have cutoff : paperMaskCutoff r + 2 * paperSourceDegree r = paperGridSize r / 2 := by
    unfold paperMaskCutoff
    omega
  have threshold : paperMaskCutoff r + paperSourceDegree r =
      paperGridSize r / 2 - paperSourceDegree r := by omega
  rw [paperLowerCap, ← threshold]
  exact lowerBoundScale (by omega) grid even cutoff (by unfold paperMaskCount; omega)

private theorem paperSourceDegree_leaves_reserves {r : ℕ} (large : 32 ≤ r) :
    4 * (r ^ 4 + 1) ≤ paperSourceDegree r := by
  induction r, large using Nat.le_induction with
  | base => decide
  | succ r large ih =>
    have exp : paperSourceDegree (r + 1) = 2 * paperSourceDegree r := by
      unfold paperSourceDegree
      rw [Nat.add_sub_cancel, show r = r - 1 + 1 by omega, pow_succ']
      congr 2
    have sq : r ^ 2 ≤ r ^ 3 := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have cube : r ≤ r ^ 3 := by
      simpa only [pow_one] using
        (show r ^ 1 ≤ r ^ 3 from Nat.pow_le_pow_right (by omega) (by decide))
    have scale : 15 * r ^ 3 ≤ r ^ 4 := by
      calc
        15 * r ^ 3 ≤ r * r ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = r ^ 4 := (pow_succ' r 3).symm
    have succPow : (r + 1) ^ 4 + 1 ≤ 2 * (r ^ 4 + 1) := by
      calc
        (r + 1) ^ 4 + 1 = r ^ 4 + 4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 2 := by ring
        _ ≤ 2 * (r ^ 4 + 1) := by omega
    rw [exp]
    calc
      4 * ((r + 1) ^ 4 + 1) ≤ 4 * (2 * (r ^ 4 + 1)) := Nat.mul_le_mul_left _ succPow
      _ = 2 * (4 * (r ^ 4 + 1)) := by ring
      _ ≤ 2 * paperSourceDegree r := Nat.mul_le_mul_left _ ih

/-- The readout has enough reserve labels and the projected witness fits
below the cap once `r` is large. The stated threshold is sufficient. -/
theorem paperReadoutBudget {r : ℕ} (large : 32 ≤ r) :
    paperMaskCutoff r + 1 ≤ paperGridSize r - r * (r ^ 4 + 1) ∧ r ^ 4 < paperLowerCap r := by
  have units := paperSourceDegree_leaves_reserves large
  have size : 4 * paperSourceDegree r ≤ paperGridSize r :=
    Nat.mul_le_mul_right _ (show 4 ≤ r by omega)
  have reserve : 4 * (r * (r ^ 4 + 1)) ≤ paperGridSize r := by
    change _ ≤ r * paperSourceDegree r
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ units
  have threshold : paperMaskCutoff r + 1 ≤ paperGridSize r / 2 + 1 :=
    Nat.succ_le_succ (Nat.sub_le _ _)
  have cap : paperGridSize r / 2 - paperSourceDegree r ≤ paperLowerCap r := by
    unfold paperLowerCap
    exact Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · exact threshold.trans (by omega)
  · exact (show r ^ 4 < paperGridSize r / 2 - paperSourceDegree r by omega).trans_le cap

theorem uniformProbability_mono {Ω : Type*} [Fintype Ω] {E G : Ω → Prop}
    (included : ∀ x, E x → G x) : uniformProbability E ≤ uniformProbability G := by
  unfold uniformProbability
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective
    (fun x : {x // E x} => (⟨x.val, included x.val x.property⟩ : {x // G x}))
    (fun _ _ h => Subtype.ext (congrArg (fun x : {x // G x} => x.val) h))

theorem uniformProbability_union_le {Ω : Type*} [Fintype Ω] (E G : Ω → Prop) :
    uniformProbability (fun x => E x ∨ G x) ≤ uniformProbability E + uniformProbability G := by
  classical
  unfold uniformProbability
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have counts : Nat.card {x // E x ∨ G x} ≤ Nat.card {x // E x} + Nat.card {x // G x} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.filter_or]
    exact Finset.card_union_le _ _
  exact_mod_cast counts

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "Row" r => MvPolynomial (Fin r) F

omit [Field F] [Fintype F] [DecidableEq F] in
theorem sampleGrid_card {n : ℕ} (draw : OrderedSample F n) : (sampleGrid draw).card = n := by
  simp [sampleGrid]

omit [Fintype F] in
/-- The every-draw upper bound with the paper's source-degree ceiling. -/
theorem paperUpperBound {r : ℕ} (arity : 0 < r)
    (draw : OrderedSample F (paperGridSize r)) (source : Row r)
    (sourceDegree : source.totalDegree ≤ paperGridSize r) :
    lastFallDegree (sharedGridSystem (sampleGrid draw) source) ≤ r * (paperGridSize r - 1) + 1 := by
  have size : 0 < paperGridSize r := by unfold paperGridSize; positivity
  have nonempty : (sampleGrid draw).Nonempty := by rw [← Finset.card_pos, sampleGrid_card]; exact size
  have upper := sharedGrid_lastFallDegree_le (sampleGrid draw) nonempty source
  rw [sampleGrid_card, Fintype.card_fin] at upper
  have fits : paperGridSize r ≤ r * (paperGridSize r - 1) + 1 := by
    have m := Nat.mul_le_mul_right (paperGridSize r - 1) (show 1 ≤ r by omega)
    omega
  exact upper.trans (max_le (sourceDegree.trans fits) (max_le fits le_rfl))

omit [Fintype F] in
/-- The precise lower-bound assertion for one draw, once the two tests used
by the paper have been established for that draw. -/
theorem paperLowerCap_le_of_verified_tests {r : ℕ} (rPositive : 0 < r)
    (draw : OrderedSample F (paperGridSize r)) (source : Row r)
    (short : (solutionProjection (sampleGrid draw) source).card < paperLowerCap r)
    (coefficientTest : ∀ q : Row r,
      (∀ i, q.degreeOf i < (sampleGrid draw).card) →
      IsMasked (paperMaskCutoff r + 1) (paperMaskCount r) q →
      (gridNormal (sampleGrid draw) (source * q)).totalDegree ≤ paperLowerCap r - 1 →
      IsMasked (paperMaskCutoff r) (paperMaskCount r) q)
    (readout : ¬ HasMaskedGridWitness (sampleGrid draw) source
      (paperMaskCutoff r + 1) (paperMaskCount r)
      (symmetricReadout (projectionPolynomial (sampleGrid draw) source))) :
    paperLowerCap r ≤ lastFallDegree (sharedGridSystem (sampleGrid draw) source) := by
  have gridNonempty : (sampleGrid draw).Nonempty := by
    rw [← Finset.card_pos, sampleGrid_card, paperGridSize]
    exact Nat.mul_pos rPositive (by positivity)
  apply lastFallDegree_ge_of_missing_projection (sampleGrid draw) gridNonempty source short
  intro paid
  exact readout (hasMaskedGridWitness_of_mem_cappedSpace _ gridNonempty source
    (paperLowerCap r - 1) (paperMaskCutoff r) (paperMaskCount r) coefficientTest paid)

omit [Fintype F] in
/-- Combine the actual grid stencils, short ideal witness, and support
invariant for one draw. The input matrices are the tensor readouts of Section 6. -/
theorem paperLowerCap_le_of_readoutDet {r : ℕ} (rPositive : 0 < r)
    (draw : OrderedSample F (paperGridSize r)) (source : Row r)
    (budget : r ^ 4 < paperLowerCap r)
    (projectionSize : (solutionProjection (sampleGrid draw) source).card ≤ r ^ 4)
    (coefficientTest : ∀ q : Row r,
      (∀ i, q.degreeOf i < (sampleGrid draw).card) →
      IsMasked (paperMaskCutoff r + 1) (paperMaskCount r) q →
      (gridNormal (sampleGrid draw) (source * q)).totalDegree ≤ paperLowerCap r - 1 →
      IsMasked (paperMaskCutoff r) (paperMaskCount r) q)
    (nodes : Fin (r ^ 4 + 1) → Fin r → Finset F) (tested : Finset (Fin r))
    (contained : ∀ j i, nodes j i ⊆ sampleGrid draw) (enoughAxes : paperMaskCount r < tested.card)
    (wide : ∀ j, ∀ i ∈ tested, paperMaskCutoff r + 1 ≤ (nodes j i).card - 1)
    (noRoot : ∀ j, ∀ x : ∀ i, ↥(nodes j i), eval (fun i => (x i : F)) source ≠ 0)
    (invertible : (gridReadoutMatrix nodes source).det ≠ 0) :
    paperLowerCap r ≤ lastFallDegree (sharedGridSystem (sampleGrid draw) source) := by
  apply paperLowerCap_le_of_verified_tests rPositive draw source (projectionSize.trans_lt budget) coefficientTest
  exact noMaskedGridWitness_of_readoutDet _ source nodes tested contained enoughAxes wide noRoot invertible
    (projectionPolynomial_monic _ _).ne_zero (by rw [projectionPolynomial_natDegree]; omega)

/-- Combine the stencil failure and the projection failure on the paper's
ordered-grid and independent-target experiment, given the coefficient and
readout hypotheses for the source family. -/
theorem paperLowerBound_failure_le {r : ℕ} (rPositive : 0 < r)
    (budget : r ^ 4 < paperLowerCap r) (sourceAt : F → Row r)
    (stencilGood : OrderedSample F (paperGridSize r) → Prop)
    (coefficientTest : ∀ (draw : OrderedSample F (paperGridSize r)) (q : Row r),
      (∀ i, q.degreeOf i < (sampleGrid draw).card) →
      IsMasked (paperMaskCutoff r + 1) (paperMaskCount r) q →
      (gridNormal (sampleGrid draw) (sourceAt draw.1 * q)).totalDegree ≤ paperLowerCap r - 1 →
      IsMasked (paperMaskCutoff r) (paperMaskCount r) q)
    (readout : ∀ draw, stencilGood draw → (solutionProjection (sampleGrid draw) (sourceAt draw.1)).card ≤ r ^ 4 →
      ¬ HasMaskedGridWitness (sampleGrid draw) (sourceAt draw.1)
        (paperMaskCutoff r + 1) (paperMaskCount r)
        (symmetricReadout (projectionPolynomial (sampleGrid draw) (sourceAt draw.1)))) :
    uniformProbability (fun draw : OrderedSample F (paperGridSize r) =>
      lastFallDegree (sharedGridSystem (sampleGrid draw) (sourceAt draw.1)) < paperLowerCap r)
      ≤ uniformProbability (fun draw => ¬ stencilGood draw) +
        uniformProbability (fun draw : OrderedSample F (paperGridSize r) =>
          r ^ 4 < (solutionProjection (sampleGrid draw) (sourceAt draw.1)).card) := by
  refine (uniformProbability_mono ?_).trans (uniformProbability_union_le _ _)
  intro draw insufficient
  by_cases stencil : stencilGood draw
  · by_cases small : (solutionProjection (sampleGrid draw) (sourceAt draw.1)).card ≤ r ^ 4
    · exact (not_lt_of_ge (paperLowerCap_le_of_verified_tests rPositive draw (sourceAt draw.1)
        (small.trans_lt budget) (coefficientTest draw) (readout draw stencil small)) insufficient).elim
    · exact Or.inr (lt_of_not_ge small)
  · exact Or.inl stencil

/-- The failure bound on the original experiment, with the stencil failure
and the per-profile zero estimate as explicit inputs. -/
theorem paperLowerBound_failure_le_of_boundedDensity {r C : ℕ}
    (large : 32 ≤ r) (hC : C ≤ r)
    (density : paperGridSize r ^ r ≤ C * r.factorial * Fintype.card F)
    (sourceAt : F → Row r) (stencilGood : OrderedSample F (paperGridSize r) → Prop)
    (coefficientTest : ∀ (draw : OrderedSample F (paperGridSize r)) (q : Row r),
      (∀ i, q.degreeOf i < (sampleGrid draw).card) →
      IsMasked (paperMaskCutoff r + 1) (paperMaskCount r) q →
      (gridNormal (sampleGrid draw) (sourceAt draw.1 * q)).totalDegree ≤ paperLowerCap r - 1 →
      IsMasked (paperMaskCutoff r) (paperMaskCount r) q)
    (readout : ∀ draw, stencilGood draw → (solutionProjection (sampleGrid draw) (sourceAt draw.1)).card ≤ r ^ 4 →
      ¬ HasMaskedGridWitness (sampleGrid draw) (sourceAt draw.1)
        (paperMaskCutoff r + 1) (paperMaskCount r)
        (symmetricReadout (projectionPolynomial (sampleGrid draw) (sourceAt draw.1))))
    (symmetric : ∀ (t : F) (x : Fin r → F) (e : Equiv.Perm (Fin r)),
      eval (x ∘ e) (sourceAt t) = 0 ↔ eval x (sourceAt t) = 0)
    (perProfile : ∀ p : CountedGridProfile (paperGridSize r) r,
      uniformProbability (fun draw : OrderedSample F (r - p.1.val) =>
        evaluateProfile p draw.2 (sourceAt draw.1) = 0) ≤
          (6 / (Fintype.card F : ℚ)) * 2 ^ p.1.val) :
    uniformProbability (fun draw : OrderedSample F (paperGridSize r) =>
      lastFallDegree (sharedGridSystem (sampleGrid draw) (sourceAt draw.1)) < paperLowerCap r)
      ≤ uniformProbability (fun draw => ¬ stencilGood draw) + 12 * (C : ℚ) / (r : ℚ) ^ 3 := by
  apply (paperLowerBound_failure_le (by omega) (paperReadoutBudget large).2 sourceAt stencilGood
    coefficientTest readout).trans
  apply add_le_add_right
  exact (uniformProbability_mono (fun _ h => le_of_lt h)).trans
    (solutionProjectionTailBoundedDensity r C (by omega) hC density sourceAt symmetric perProfile)

end

section ConcreteSemaev

universe u

variable {F K : Type u} [Field F] [Fintype F] [DecidableEq F] [Field K] [Algebra F K] [IsAlgClosed K]

omit [Fintype F] [Field K] [Algebra F K] [IsAlgClosed K] in
/-- The deterministic bound for the actual canonical Semaev polynomial
and every draw in the paper's experiment. -/
theorem paperSemaevUpperBound (W : WeierstrassCurve.Affine F) (n : ℕ)
    (draw : OrderedSample F (paperGridSize (n+1))) :
    lastFallDegree (sharedGridSystem (sampleGrid draw) (recursiveSemaevAt n W draw.1)) ≤
      (n+1) * (paperGridSize (n+1) - 1) + 1 := by
  apply paperUpperBound (by omega) draw
  rw [recursiveSemaevAt_totalDegree]
  rfl

/-- The high-probability assembly for the actual recursive Semaev
polynomial. Its sampling input is Hasse's bound for the base curve. -/
theorem paperSemaevLowerBound_failure_le_of_hasse
    (W : WeierstrassCurve.Affine F) [(W.baseChange K).IsElliptic]
    {n C : ℕ} (large : 32 ≤ n + 1) (hC : C ≤ n + 1)
    (density : paperGridSize (n + 1) ^ (n + 1) ≤ C * (n + 1).factorial * Fintype.card F)
    (odd : Odd (Nat.card (W.baseChange F).Point))
    (hasse : |(Nat.card (W.baseChange F).Point : ℝ) -
      ((Fintype.card F : ℝ) + 1)| ≤ 2 * Real.sqrt (Fintype.card F))
    (stencilGood : OrderedSample F (paperGridSize (n + 1)) → Prop)
    (coefficientTest : ∀ (draw : OrderedSample F (paperGridSize (n + 1))) (q : MvPolynomial (Fin (n+1)) F),
      (∀ i, q.degreeOf i < (sampleGrid draw).card) →
      IsMasked (paperMaskCutoff (n+1) + 1) (paperMaskCount (n+1)) q →
      (gridNormal (sampleGrid draw) (recursiveSemaevAt n W draw.1 * q)).totalDegree ≤
        paperLowerCap (n+1) - 1 → IsMasked (paperMaskCutoff (n+1)) (paperMaskCount (n+1)) q)
    (readout : ∀ draw, stencilGood draw →
      (solutionProjection (sampleGrid draw) (recursiveSemaevAt n W draw.1)).card ≤ (n+1) ^ 4 →
      ¬ HasMaskedGridWitness (sampleGrid draw) (recursiveSemaevAt n W draw.1)
        (paperMaskCutoff (n+1) + 1) (paperMaskCount (n+1))
        (symmetricReadout (projectionPolynomial (sampleGrid draw) (recursiveSemaevAt n W draw.1)))) :
    uniformProbability (fun draw : OrderedSample F (paperGridSize (n + 1)) =>
      lastFallDegree (sharedGridSystem (sampleGrid draw) (recursiveSemaevAt n W draw.1)) < paperLowerCap (n+1))
      ≤ uniformProbability (fun draw => ¬ stencilGood draw) + 12 * (C : ℚ) / ((n+1 : ℕ) : ℚ) ^ 3 := by
  classical
  apply (paperLowerBound_failure_le (by omega) (paperReadoutBudget large).2 (recursiveSemaevAt n W)
    stencilGood coefficientTest readout).trans
  apply add_le_add_right
  exact (uniformProbability_mono (fun _ h => le_of_lt h)).trans
    (recursiveSemaevProjectionTail_of_hasse (K := K) W n C (by omega) hC density odd hasse)

end ConcreteSemaev

end

end SemaevLastFall
